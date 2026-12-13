import OAI.LinearAlgebra.SpectralBooks.ExactExponent
#print axioms OAI.LinearAlgebra.SpectralBooks.square_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.dual_exponent
#print axioms OAI.LinearAlgebra.SpectralBooks.rectangular_exponent
#print axioms OAI.LinearAlgebra.MatrixExponent.omega_eq
open Lean in
run_cmd do
  let env ← getEnv
  let mut ax := #[]
  for (n, ci) in env.constants.toList do
    if let .axiomInfo _ := ci then ax := ax.push n
  IO.println s!"ALL AXIOMS IN ENVIRONMENT ({ax.size}): {ax.qsort (fun a b => a.toString < b.toString)}"
  IO.println s!"modules imported: {env.header.moduleNames.size}"
