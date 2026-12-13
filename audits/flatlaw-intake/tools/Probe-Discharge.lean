-- NOT ELABORATED in the 2026-12-14 pass. Written by the auditor, mirroring
-- OAI/LinearAlgebra/SpectralBooks/StudentTestFromBook.lean:26-34.
-- Claim under test: the headline's extra hypotheses (CAT(0) of the ambient space,
-- `JointlyConvexDiagonal`) are discharged by proved in-tree theorems, so the
-- headline yields the paper's Theorem 5.3 for EVERY `SpectralPlacementPrices` and
-- every isometric copy of a finite-dimensional Euclidean space.
-- Closure: 380 project modules; needs the external `FixedPointTheorems` package
-- (Brouwer), which the repository's lakefile.lean fetches and patches; vendor it
-- by hand as in the 2026-10-08 report rather than running that lakefile.
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension

open OAI.LinearAlgebra.SpectralBooks

theorem probe_meanWidth_law_any_flat {K : Type*} [Field K] {X : Type} [MetricSpace X]
    (P : SpectralPlacementPrices K X)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E → X) (he : Isometry e) (S : Finset E) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS := by
  classical
  let Q := P.pullback e he
  let hY := innerProductSpace_catZero E
  rw [← P.diagonal_pullback e he]
  have hjoint : Q.JointlyConvexDiagonal hY :=
    Q.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K)
  simpa using Q.flatDiagonalLaw_isometry hY hjoint isometry_id S hS

#print axioms probe_meanWidth_law_any_flat
