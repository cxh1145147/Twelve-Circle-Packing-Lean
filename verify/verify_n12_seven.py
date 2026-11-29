"""Exact finite arithmetic for the six-point strip paper (standard library).

python -B verify/verify_n12_seven.py [case] [--trace]
The trace prints every improving bound, in proof order. Coordinates are real;
only upper bounds are rounded, always outwards. No prior certificates are read.
"""
import argparse
from itertools import combinations, permutations, product
from math import isqrt

H = 1000
D = [(1,0),(0,1),(1,1),(1,-1),(5,3),(5,-3),(3,5),(3,-5)]
D += [(-a,-b) for a,b in D]
PATTERNS = dict(A1='112121211', A2='112121311', A3='112131211', A4='113121311',
                B1='112211131', B2='112311131', B3='113211131')
CASES = ('A1','A2','A3','A4','B1L','B1R','B2','B3')
EXPECTED = {
    'A1': (5, ('gap', 5, 6, 0, 3415, 3862, 3862, 4368)),
    'A2': (7, ('diagonal', 0, 9, -16)),
    'A3': (30, ('radius', 33)),
    'A4': (41, ('radius', 37)),
    'B1L': (8, ('gap', 2, 3, 0, 3000, 3508, 4351, 3881)),
    'B1R': (24, ('radius', 42)),
    'B2': (7, ('diagonal', 2, 6, -318)),
    'B3': (11, ('radius', 26)),
}
EIGHTH = '113311131'
CELLS = {'1': [(0,5,0,5)], '2': [(0,2,0,2),(3,5,3,5)], '3': [(0,2,3,5),(3,5,0,2)]}
Q = [(5*(2*(k%2)+(k//2)%2),3*(k//2)) for k in range(12)]
TRACE = False

def check(condition, message):
    if not condition: raise ValueError(message)

def pattern_boxes(pattern):
    result=[]
    for k,t in enumerate(pattern):
        x,y=5*(k%3),5*(k//3)
        result.extend((x+l,x+h,y+d,y+u) for l,h,d,u in CELLS[t])
    return result

def boxes(case):
    result = pattern_boxes(PATTERNS[case[:2]])
    if case=='B1L': result[6]=(5,8,5,10)
    if case=='B1R': result[6]=(8,10,5,10)
    return result+[(0,0,0,0)]

def target(case):
    if case[:2] in ('A3','B1'):
        return [Q[i] for i in (0,2,1,3,4,6,5,7,8,10,9,11)]
    if case=='A4':
        return [(x,15-y) for x,y in (Q[i] for i in (8,10,9,11,4,6,5,7,0,2,1,3))]
    if case=='B3':
        return [(y,15-x) for x,y in (Q[i] for i in (3,7,9,11,1,2,5,10,0,4,6,8))]

def support(box,e):
    a,b,c,d=box; x,y=e
    return H*(max(x*a,x*b)+max(y*c,y*d))

def det(e,f): return e[0]*f[1]-e[1]*f[0]

def terms(e,f):
    s=det(e,f)
    if not s: return []
    out=[]
    for k,g in enumerate(D):
        l,m=det(g,f),det(e,g)
        if s<0: l,m=-l,-m
        if min(l,m)>=0: out.append((k,l,m,abs(s)))
    return out

FIXED=[(a,b,terms(D[a],D[b])) for a,b in combinations(range(16),2)]

def combine(out,terms_,rhs1,rhs2,origin):
    for k,l,m,s in terms_:
        h=-((-l*rhs1-m*rhs2)//s)
        if h<out[k]:
            out[k]=h
            if TRACE: print(' C',origin,'=>',k,h,'weights',l,m,'/',s,'rhs',rhs1,rhs2)

def solve(case):
    B=boxes(case); points=target(case)
    # U[k][i][j] bounds D[k] dot H(Pj-Pi). P12 is a fixed origin.
    U=[[[support(B[j],e)+support(B[i],(-e[0],-e[1])) if i!=j else 0
         for j in range(13)] for i in range(13)] for e in D]
    if case in ('A3','A4'):
        k=10 if case=='A3' else 11
        U[k][5][6]=U[(k+8)%16][6][5]=0
    for turn in range(1,52):
        for k,M in enumerate(U):
            for p in range(13):
                for i in range(13):
                    for j in range(13):
                        total=M[i][p]+M[p][j]
                        if total<M[i][j]:
                            if TRACE: print('T',turn,k,i,j,'via',p,M[i][p],M[p][j],'=>',total)
                            M[i][j]=total
                            if i==j and total<0: return turn,('diagonal',k,i,total)
        for i,j in combinations(range(13),2):
            v=[M[i][j] for M in U]
            if TRACE: print('P',turn,i,j,'inputs',v)
            for k in range(8):
                if -v[k+8]>v[k]: return turn,('interval',i,j,k,-v[k+8],v[k])
            if j<12:
                for a in (0,1):
                    lo,hi=-v[a+8],v[a]; m=max(abs(v[1-a]),abs(v[9-a]))
                    g=isqrt(max(0,34*H*H-m*m))
                    if lo > -g and hi < g:
                        return turn,('gap',i,j,a,lo,hi,m,g)
                    if lo > -g: v[a+8]=min(v[a+8],-g)
                    if hi < g: v[a]=min(v[a],-g)
                    if TRACE: print(' G',a,lo,hi,'perpendicular max',m,'gap',g,'=>',-v[a+8],v[a])
            out=v[:]
            for a,b,weights in FIXED:
                combine(out,weights,v[a],v[b],(a,b))
            if j<12:
                a,b,c,d=-v[8],v[0],-v[9],v[1]
                f=(-a-b,-c-d); rhs=-34*H*H-a*b-c*d
                if TRACE: print(' S endpoints',a,b,c,d,'row',f,rhs)
                for k,e in enumerate(D):
                    combine(out,terms(e,f),v[k],rhs,(k,'S'))
            for k,h in enumerate(out):
                U[k][i][j]=U[(k+8)%16][j][i]=h
        for k,M in enumerate(U):
            for i in range(13):
                if M[i][i]<0: return turn,('diagonal',k,i,M[i][i])
        if points:
            radius=max(max(U[a][12][i]-H*q,H*q+U[a][i][12])
                       for i,p in enumerate(points) for a,q in enumerate(p))
            if 20*radius<H: return turn,('radius',radius)
    raise ValueError(case+' did not close')

def verify_witnesses():
    for case in ('A3','A4','B1R','B3'):
        pts=target(case)
        def verify_points(pts,axis,ids):
            check(all(l<=x<=h and d<=y<=u for (x,y),(l,h,d,u) in zip(pts,boxes(case))), 'witness box')
            ds=[(x-X)**2+(y-Y)**2 for (x,y),(X,Y) in combinations(pts,2)]
            check(len(ds)==66 and min(ds)==34,'witness separation')
            z=[pts[i][axis] for i in ids]
            check(len(set(ids))==6 and min(z)==(10 if case=='B3' else 0) and max(z)-min(z)==5,'witness strip')
        if case=='B3': verify_points(pts,1,[5,7,8,9,10,11])
        else: verify_points(pts,0,[0,1,4,5,8,9])
        if case in ('A3','A4'):
            # Transpose cell labels, then order the two entries of each double by x.
            labels=[(k%3,k//3) for k,t in enumerate(PATTERNS[case]) for _ in CELLS[t]]
            order=sorted(range(12), key=lambda i:(labels[i][0],labels[i][1],pts[i][1]))
            verify_points([pts[i][::-1] for i in order],1,[0,1,2,3,4,6 if case=='A3' else 5])

def coverage():
    def orbit(s):
        for swap,fx,fy in product(range(2),repeat=3):
            out=['1']*9
            for k,t in enumerate(s):
                x,y=k%3,k//3
                if swap: x,y=y,x
                if fx: x=2-x
                if fy: y=2-y
                out[3*y+x]=str(5-int(t)) if fx!=fy and t!='1' else t
            yield ''.join(out)
    counts={}
    for perm in permutations(range(3)):
        for ts in product('23',repeat=3):
            vertices=[]; s=list('111111111')
            for r,(c,t) in enumerate(zip(perm,ts)):
                v=int(t=='3'); vertices.extend([(c,r+v),(c+1,r+1-v)]);s[3*r+c]=t
            if len(set(vertices))==6:
                label=min(orbit(s)); counts[label]=counts.get(label,0)+1
    check(counts==dict(zip([*PATTERNS.values(),EIGHTH],[2,4,2,2,8,4,8,4])), 'orbit counts')


def verify_eighth():
    """Recompute the 100 closed half-unit cells in section 2."""
    original_boxes = pattern_boxes(EIGHTH)
    transposed = [(2*d, 2*u, 2*l, 2*h) for l, h, d, u in original_boxes]
    left, right, bottom, top = transposed[6]
    neighbors = [transposed[i] for i in (5, 10, 2)]

    def max_distance_squared(i, j, box):
        l, h, d, u = box
        dx = max(abs(i + 1 - l), abs(i - h))
        dy = max(abs(j + 1 - d), abs(j - u))
        return dx**2 + dy**2

    row_bounds = [max(min(max_distance_squared(i, j, box) for box in neighbors)
                      for i in range(left, right)) for j in range(bottom, top)]
    check(row_bounds == [125, 117, 113, 113, 117, 125, 128, 113, 109, 106],
          'eighth representative row bounds')
    check(max(row_bounds) < 4*34, 'eighth representative strict distance')
    print('Eighth representative row bounds:', *row_bounds)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case',nargs='?',choices=CASES)
    parser.add_argument('--trace',action='store_true')
    args=parser.parse_args(); TRACE=args.trace
    for case in ([args.case] if args.case else CASES):
        turn,result=solve(case)
        check((turn, result) == EXPECTED[case], case+' terminal differs from the paper')
        print(case,turn,*result)
    verify_eighth()
    verify_witnesses(); coverage(); print('Equality witnesses and 48 -> 34 -> 8 orbit counts: OK')
