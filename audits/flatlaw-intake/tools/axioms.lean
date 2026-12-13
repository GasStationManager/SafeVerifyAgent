-- NOT RUN in the 2026-12-14 pass (no lean/lake on this machine during that pass).
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
#print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_chart
#print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_chart_of_submodular
#print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_isometry
#print axioms OAI.LinearAlgebra.SpectralBooks.flatDiagonalLaw
open Lean in
run_cmd do
  let env ← getEnv
  let mut ax := #[]
  for (n, ci) in env.constants.toList do
    if let .axiomInfo _ := ci then ax := ax.push n
  IO.println s!"ALL AXIOMS IN ENVIRONMENT ({ax.size}): {ax.qsort (fun a b => a.toString < b.toString)}"
  IO.println s!"modules imported: {env.header.moduleNames.size}"
