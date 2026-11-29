import PackingResearch.TwelveStripFinal

open PackingResearch.Twelve PackingResearch.Twelve.BottomGrid PackingResearch.Twelve.StripResearch

#print axioms five_grid_lines_force_strip
#print axioms four_grid_reduction
#print axioms EmptyGrid.population_of_empty
#print axioms EmptyGrid.oriented_of_empty
#print axioms EmptyGrid.corner_empty_adapter
#print axioms EmptyGrid.edge_empty_adapter
#print axioms EmptyGrid.center_empty_adapter
#print axioms empty_four_force_strip
#print axioms nonempty_four_force_strip
#print axioms closed_strip_claim_hand
#print axioms twelve_optimal_from_hand
#print axioms twelve_unique_from_hand

-- This environment has exactly one explicit import. Inspect the modules Lean loaded.
run_cmd
  let modules := (← Lean.getEnv).allImportedModuleNames
  for m in modules do
    let name := m.toString
    if name.startsWith "PackingResearch." then
      Lean.logInfo m!"project-import: {m}"
    if name.startsWith "PackingResearch.TwelveCerts" || name == "PackingResearch.TwelveEngine" ||
        name == "PackingResearch.TwelveGlobal" || name == "PackingResearch" then
      throwError "Unexpected dependency in the final proof: {m}"
