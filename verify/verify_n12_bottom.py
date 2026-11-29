"""Independent exact replay of the bottom-row inequality tables (stdlib only)."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import gzip
import sys


PATTERNS = '''122101221 122110212 122110213 122200133 133101331
133110213 133110313 212030212 213101312 312101213
122111211 122201131 122301121 122301131 133111211
133111311 212031211 212111121 212130112 212130113'''.split()
AXES = 24
SUBDIVIDED = {9, 10, 18}


def need(assertion, message):
    if not assertion:
        raise ValueError(message)


def compute_boxes(pattern):
    region = []
    for index, digit in enumerate(pattern):
        y0, x0 = (5*n for n in divmod(index, 3))
        if digit == '1':
            region.append((x0,x0+5,y0,y0+5))
        elif digit == '2':
            region.extend(((x0,x0+2,y0,y0+2),(x0+3,x0+5,y0+3,y0+5)))
        elif digit == '3':
            region.extend(((x0,x0+2,y0+3,y0+5),(x0+3,x0+5,y0,y0+2)))
    need(len(region) == 12, 'pattern does not have 12 points')
    return region


def diff(i,j,k):
    return tuple(int(v==2*j+k)-int(v==2*i+k) for v in range(AXES))


def signed_unit(k,s):
    return tuple((2*s-1)*int(i==k) for i in range(AXES))


def read_boxes(previous, deps, indices):
    limits = {}
    need(len(deps)==len(indices), 'wrong number of bounds')
    for key,index in zip(deps,indices):
        observed = previous[key]
        c,s = index
        need(observed[0] == signed_unit(c,s), f'row {key} is not the requested bound {index}')
        limits[c,s] = (2*s-1)*observed[1]
    return limits


def project(bounds, i,j,k):
    p,r = 2*i+k,2*j+k
    return (bounds[r,0]-bounds[p,1],bounds[r,1]-bounds[p,0])


def check_branch(record, pattern=None, cuts=()):
    handoff = pattern is None
    if handoff:
        case = record['case']
        pattern = record['pattern']
        need(1 <= case <= 20 and pattern == PATTERNS[case-1], 'wrong case label')
    q = record['scale']
    need(type(q) is int and q>0, 'scale must be a positive integer')
    boxes = compute_boxes(pattern)
    split = None
    if handoff:
        split = record['split']
        if split:
            need(case in SUBDIVIDED and split[0] == '4' and split[1] in ('0','1') and Fraction(split[2]) == Fraction(15,2), 'wrong split')
            cuts = ((int(split[0]),int(split[1]),Fraction(split[2])),)
        else:
            need(case not in SUBDIVIDED, 'missing split')
    previous = {}
    counts = Counter()
    result = None
    for rawid,step in record['steps'].items():
        key = int(rawid)
        terms = {int(k):v for k,v in step['a'].items()}
        need(set(terms) <= set(range(AXES)), 'linear term index out of range')
        a = tuple(terms.get(i,0) for i in range(AXES))
        b, deps, data, kind = (step[name] for name in ('b','needs','data','kind'))
        need(key not in previous and all(r < key for r in deps) and result is None, f'out-of-order step {key}')
        need(type(b) is int and all(type(v) is int for v in terms.values()), 'coefficient must be a true integer')
        if kind in ('input','split'):
            c,s,v = data
            need(0<=c<AXES and s in (0,1) and a==signed_unit(c,s) and b==(2*s-1)*v and not deps, 'malformed bound')
            if kind == 'input':
                need(v==q*boxes[c//2][2*(c%2)+s], 'incorrect initial corner box')
            else:
                need((c,s,Fraction(v,q)) in cuts, 'wrong branch bound')
        elif kind in ('gap','pair_conflict','secant'):
            i,j = data[:2]
            need(0<=i<12 and 0<=j<12 and i!=j, 'pair must have distinct labels')
            if kind == 'gap':
                k,d,e = data[2:]
                needed = [(2*i+k,1),(2*j+k,0)]+[(2*p+1-k,s) for p in (i,j) for s in (0,1)]
                limits = read_boxes(previous,deps,needed)
                lo,hi = project(limits,i,j,1-k)
                need(k in (0,1) and 0<=d and 0<=e and d*d+e*e<34*q*q, 'non-strict rejection of opposite direction')
                need(limits[2*i+k,1]-limits[2*j+k,0]<=d and -e<=lo and hi<=e, 'incorrect signed gap bounds')
                need(a==tuple(-v for v in diff(i,j,k)) and b==-d, 'incorrect signed-gap conclusion')
            else:
                needed = [(2*p+k,s) for p in (i,j) for k,s in product((0,1),repeat=2)]
                limits = read_boxes(previous,deps,needed)
                lx,ux = project(limits,i,j,0)
                ly,uy = project(limits,i,j,1)
                if kind == 'pair_conflict':
                    u,v = data[2:]
                    need(0<=u and 0<=v and -u<=lx and ux<=u and -v<=ly and uy<=v and u*u+v*v<34*q*q,
                         'invalid pair contradiction')
                    need(not any(a) and b==-1, 'wrong contradiction encoding')
                    result = 'strict squared distance'
                else:
                    need((lx,ux,ly,uy)==tuple(data[2:]), 'wrong secant interval')
                    need(a==tuple(-(lx+ux)*x-(ly+uy)*y for x,y in zip(diff(i,j,0),diff(i,j,1)))
                         and b==-34*q*q-lx*ux-ly*uy, 'incorrect secant row')
        elif kind in ('combine','linear_conflict'):
            if kind == 'combine':
                c,s,v = data[:3]
                need(a==signed_unit(c,s) and b==(2*s-1)*v, 'wrong derived coordinate bound')
                weights = list(map(Fraction,data[3:]))
            else:
                need(not any(a) and b==-1, 'wrong linear contradiction')
                weights = list(map(Fraction,data))
                result = 'strict linear contradiction'
            need(len(weights)==len(deps) and all(w>0 for w in weights), 'invalid nonnegative combination')
            need(tuple(sum(w*previous[r][0][j] for r,w in zip(deps,weights)) for j in range(AXES))==a
                 and sum(w*previous[r][1] for r,w in zip(deps,weights))<=b, 'weighted rows fail exact equality or constant test')
        elif kind == 'near':
            rx,ry,tr,assignment,maximum = data
            need(all(type(flag) is bool for flag in (rx,ry,tr)) and sorted(assignment)==list(range(12)), 'invalid diamond symmetry or relabelling')
            limits = read_boxes(previous,deps,list(product(range(AXES),(0,1))))
            error = 0
            for i,j in enumerate(assignment):
                u,v = 5*(2*(j%2)+(j//2)%2),3*(j//2)
                x,y = (v,u) if tr else (u,v)
                x,y = (15-x if rx else x),(15-y if ry else y)
                error = max(error,*(abs(limits[2*i+k,s]-q*z) for k,z in enumerate((x,y)) for s in (0,1)))
            need(error==maximum and 20*error<q and not any(a) and b==0, 'diamond locality is not strict')
            result = f'diamond via local uniqueness, max error <= {Fraction(error,q)}'
        else:
            raise ValueError(f'unsupported step {kind}')
        previous[key] = (a,b)
        counts[kind] += 1
    need(result and key == record['last'], 'missing or wrongly positioned conclusion')
    if handoff:
        need(counts['split']==len(cuts), 'unexpected split row count')
    return counts, result, int(split[1]) if split else None


def coverage_sets():
    full = set()
    reflection = str.maketrans('23','32')
    def mirror(s):
        return ''.join(s[r:r+3][::-1].translate(reflection) for r in (0,3,6))
    for state in product('0123',repeat=9):
        n = [int(min('2',c)) for c in state]
        pools = [sum(n[3*r:3*r+3]) for r in range(3)]
        if pools not in ([5,2,5],[5,3,4]):
            continue
        pools = [sum(n[c::3]) for c in range(3)]
        if pools not in ([4,4,4],[5,2,5],[5,3,4],[4,3,5]):
            continue
        if any(sum(n[k+t]==2 for t in (0,1,3,4))>2 for k in (0,1,3,4)):
            continue
        vertices = set()
        legal = True
        for k,c in enumerate(state):
            r,col = divmod(k,3)
            corners = {'2':((0,0),(1,1)), '3':((0,1),(1,0))}.get(c,())
            for x,y in corners:
                v = (col+x,r+y)
                legal = legal and v not in vertices
                vertices.add(v)
        if legal:
            full.add(''.join(state))
    reps = {min(s,mirror(s)) for s in full}
    handoff_reps = {min(s,mirror(s)) for s in PATTERNS}
    need(full and all(mirror(s) in full for s in full) and handoff_reps <= reps, 'bad reflection coverage')
    return full,reps,handoff_reps


def coverage_baseline():
    full,reps,handoff = coverage_sets()
    return len(full),len(reps),len(handoff),len(reps-handoff)


def reject_duplicate_keys(pairs):
    result = dict(pairs)
    need(len(result)==len(pairs), 'duplicate JSON key')
    return result


def verify_archive(path):
    raw = path.read_bytes()
    print('sha256',sha256(raw).hexdigest())
    archive = json.loads(gzip.decompress(raw), object_pairs_hook=reject_duplicate_keys)
    counts = Counter()
    verdicts = Counter()
    full,reps,_ = coverage_sets()
    need(set(archive)==reps, 'archive has missing or extraneous grid classes')

    def inspect(pattern, branch, known=()):
        if 'cut' not in branch:
            need(set(branch)=={'scale','last','steps'}, 'unexpected leaf format')
            steps, verdict, _ = check_branch(branch, pattern, known)
            counts.update(steps)
            verdicts['diamond' if verdict.startswith('diamond') else verdict] += 1
            return len(known)
        need(set(branch)=={'cut','le','ge'}, 'every cut needs both closed sides')
        col, val = branch['cut']
        need(type(col) is int and 0<=col<AXES and len(known)<2, 'invalid split index or depth')
        t = Fraction(val)
        need(0<t<15, 'split outside the coordinate range')
        return max(inspect(pattern,branch['le'],known+((col,1,t),)),
                   inspect(pattern,branch['ge'],known+((col,0,t),)))

    by_depth = Counter()
    for pattern, proof in archive.items():
        before = sum(verdicts.values())
        depth = inspect(pattern,proof)
        leaves = sum(verdicts.values())-before
        by_depth[(depth,leaves)] += 1
        print(pattern, f'depth={depth} branches={leaves}')
    print('coarse grid orientations',len(full),'reflection classes',len(reps))
    print('classes by (maximum split depth, leaves)',dict(sorted(by_depth.items())))
    print('branches',sum(verdicts.values()),dict(sorted(verdicts.items())))
    print('certified rows',sum(counts.values()),dict(sorted(counts.items())))
    print('Exact replay passed for all bottom-row grid orientations up to horizontal reflection.')


def main(path):
    raw = path.read_bytes()
    records = json.loads(raw, object_pairs_hook=reject_duplicate_keys)
    print('sha256',sha256(raw).hexdigest())
    all_counts = Counter()
    sides = {i:set() for i in range(1,21)}
    for record in records:
        counts,result,side = check_branch(record)
        i = record['case']
        need(side not in sides[i],f'duplicate branch for case {i}')
        sides[i].add(side)
        all_counts.update(counts)
        print(f'{i:02d} {record["pattern"]} side={side} q={record["scale"]} rows={sum(counts.values())}: {result}')
    need(all(s==({0,1} if i in SUBDIVIDED else {None}) for i,s in sides.items()), 'incomplete handoff coverage')
    print('certified rows',sum(all_counts.values()),dict(sorted(all_counts.items())))
    raw_count,reps,list_count,outside = coverage_baseline()
    print('coarse grid orientations',raw_count,'reflection classes',reps,'handoff classes',list_count,'outside handoff list',outside)
    print('Exact replay passed for the 20 named configurations.')


if __name__ == '__main__':
    default_archive = (Path(__file__).resolve().parent.parent / 'evidence' /
                       'n12_five_hand_bottom' / 'n12_bottom_all_grid_proofs.json.gz')
    path = Path(sys.argv[1]) if len(sys.argv)>1 else default_archive
    (verify_archive if path.suffix=='.gz' else main)(path)
