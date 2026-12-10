import Mathlib

/-- A binary refinement of a cotree, with `true` for join and `false` for union. -/
inductive MannaMandalTuraProblem146.Cotree where
  | leaf
  | branch (isJoin : Bool) (left right : MannaMandalTuraProblem146.Cotree)

/-- The vertices of the represented graph are the leaves. -/
def MannaMandalTuraProblem146.Cotree.Vertex : MannaMandalTuraProblem146.Cotree → Type
  | .leaf => Unit
  | .branch _ left right =>
      MannaMandalTuraProblem146.Cotree.Vertex left ⊕ MannaMandalTuraProblem146.Cotree.Vertex right

noncomputable def MannaMandalTuraProblem146.Cotree.vertexFintype :
    (tree : MannaMandalTuraProblem146.Cotree) → Fintype tree.Vertex
  | .leaf => (inferInstance : Fintype Unit)
  | .branch _ left right => by
      change Fintype (left.Vertex ⊕ right.Vertex)
      letI := MannaMandalTuraProblem146.Cotree.vertexFintype left
      letI := MannaMandalTuraProblem146.Cotree.vertexFintype right
      infer_instance

noncomputable instance MannaMandalTuraProblem146.instFintypeVertex
    (tree : MannaMandalTuraProblem146.Cotree) : Fintype tree.Vertex := tree.vertexFintype

def MannaMandalTuraProblem146.Cotree.leafCount : MannaMandalTuraProblem146.Cotree → ℕ
  | .leaf => 1
  | .branch _ left right =>
      MannaMandalTuraProblem146.Cotree.leafCount left + MannaMandalTuraProblem146.Cotree.leafCount right

/-- Distances across the two children, measured in the full join-rooted graph. -/
noncomputable def MannaMandalTuraProblem146.crossDistance (isJoin : Bool) : ℝ :=
  if isJoin then 1 else 2

/-- For distinct leaves the lowest common ancestor gives distance one or two. -/
noncomputable def MannaMandalTuraProblem146.Cotree.distance :
    (tree : MannaMandalTuraProblem146.Cotree) → tree.Vertex → tree.Vertex → ℝ
  | .leaf, _, _ => 0
  | .branch _ left _, .inl u, .inl v => MannaMandalTuraProblem146.Cotree.distance left u v
  | .branch _ _ right, .inr u, .inr v => MannaMandalTuraProblem146.Cotree.distance right u v
  | .branch isJoin _ _, .inl _, .inr _ => MannaMandalTuraProblem146.crossDistance isJoin
  | .branch isJoin _ _, .inr _, .inl _ => MannaMandalTuraProblem146.crossDistance isJoin

/-- The distance matrix plus the diagonal of its row sums. -/
noncomputable def MannaMandalTuraProblem146.distanceSignlessLaplacian
    (tree : MannaMandalTuraProblem146.Cotree) : Matrix tree.Vertex tree.Vertex ℝ := by
  classical
  let D : Matrix tree.Vertex tree.Vertex ℝ := fun u v => tree.distance u v
  exact Matrix.diagonal (fun u => Finset.univ.sum (fun v : tree.Vertex => D u v)) + D

/-- The cotree recurrence at external transmission `s`, returning `(P, R)`. -/
noncomputable def MannaMandalTuraProblem146.Cotree.polynomials :
    MannaMandalTuraProblem146.Cotree → ℝ → Polynomial ℝ × Polynomial ℝ
  | .leaf, s => (Polynomial.X - Polynomial.C s, 1)
  | .branch isJoin left right, s =>
      let c := MannaMandalTuraProblem146.crossDistance isJoin
      let (leftP, leftR) := MannaMandalTuraProblem146.Cotree.polynomials left (s + c * (right.leafCount : ℝ))
      let (rightP, rightR) := MannaMandalTuraProblem146.Cotree.polynomials right (s + c * (left.leafCount : ℝ))
      (leftP * rightP - Polynomial.C (c ^ 2) * leftR * rightR,
        leftR * rightP + leftP * rightR + Polynomial.C (2 * c) * leftR * rightR)

/-- Second-largest real root, with each occurrence counted by its multiplicity. -/
def MannaMandalTuraProblem146.IsSecondLargestRoot (p : Polynomial ℝ) (x : ℝ) : Prop := by
  classical
  exact (p.roots.filter (fun y => x < y)).card ≤ 1 ∧
    2 ≤ (p.roots.filter (fun y => x ≤ y)).card

/-- Open Problem 14.6, first clause. Every join-rooted cotree gives the exact
second-largest distance signless Laplacian eigenvalue by the stated recurrence. -/
def wishpool_target_prop : Prop := by
  classical
  exact ∀ left right : MannaMandalTuraProblem146.Cotree,
    let tree := MannaMandalTuraProblem146.Cotree.branch true left right
    ∃ x : ℝ,
      MannaMandalTuraProblem146.IsSecondLargestRoot (tree.polynomials 0).1 x ∧
      MannaMandalTuraProblem146.IsSecondLargestRoot
        (MannaMandalTuraProblem146.distanceSignlessLaplacian tree).charpoly x
