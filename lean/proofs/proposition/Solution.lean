import Target
import Mathlib

open MannaMandalTuraProblem146

theorem CographProof.secondLargestReal (s : Multiset ℝ) (h : 2 ≤ s.card) :
    ∃ x : ℝ, (s.filter (fun y => x < y)).card ≤ 1 ∧
      2 ≤ (s.filter (fun y => x ≤ y)).card := by
  classical
  have hs : s.toFinset.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have : s = 0 := by simpa using he
    simp [this] at h
  let a := s.toFinset.max' hs
  have ha : a ∈ s := by
    simpa [a] using Finset.max'_mem s.toFinset hs
  let t := s.erase a
  have hcard : t.card + 1 = s.card := Multiset.card_erase_add_one ha
  have ht : t.toFinset.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have : t = 0 := by simpa using he
    simp [this] at hcard
    omega
  let b := t.toFinset.max' ht
  have hb : b ∈ t := by
    simpa [b] using Finset.max'_mem t.toFinset ht
  have hab : b ≤ a :=
    Finset.le_max' s.toFinset b (by simpa using Multiset.mem_of_mem_erase hb)
  have heq : a ::ₘ t = s := Multiset.cons_erase ha
  have hzero : t.filter (fun y => b < y) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro y hy
    obtain ⟨hyt, hby⟩ := Multiset.mem_filter.mp hy
    exact (not_lt_of_ge (Finset.le_max' t.toFinset y (by simpa using hyt))) hby
  have hpos : 0 < (t.filter (fun y => b ≤ y)).card := by
    apply Multiset.card_pos.mpr
    intro hz
    have hmem : b ∈ t.filter (fun y => b ≤ y) := Multiset.mem_filter.mpr ⟨hb, le_rfl⟩
    rw [hz] at hmem
    exact Multiset.notMem_zero b hmem
  refine ⟨b, ?_, ?_⟩
  · rw [← heq]
    by_cases hba : b < a
    · simp [Multiset.filter_cons_of_pos _ hba, hzero]
    · simp [Multiset.filter_cons_of_neg _ hba, hzero]
  · rw [← heq, Multiset.filter_cons_of_pos _ hab, Multiset.card_cons]
    exact Nat.succ_le_succ hpos

theorem CographProof.vertexCard (tree : Cotree) :
    Fintype.card tree.Vertex = tree.leafCount := by
  induction tree with
  | leaf => exact Fintype.card_unit
  | branch label left right hl hr =>
    change Fintype.card (left.Vertex ⊕ right.Vertex) = left.leafCount + right.leafCount
    rw [Fintype.card_sum, hl, hr]

theorem CographProof.distanceSymm (tree : Cotree) (u v : tree.Vertex) :
    tree.distance u v = tree.distance v u := by
  induction tree with
  | leaf => rfl
  | branch label left right hl hr =>
    change left.Vertex ⊕ right.Vertex at u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact hl u v
      | inr v => rfl
    | inr u =>
      cases v with
      | inl v => rfl
      | inr v => exact hr u v

theorem CographProof.matrixHermitian (tree : Cotree) :
    (distanceSignlessLaplacian tree).IsHermitian := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp [Matrix.conjTranspose_apply]
  · simp only [Matrix.conjTranspose_apply, star_trivial, distanceSignlessLaplacian]
    let transmission := fun u : tree.Vertex => ∑ v : tree.Vertex, tree.distance u v
    change Matrix.diagonal transmission v u + tree.distance v u =
      Matrix.diagonal transmission u v + tree.distance u v
    rw [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h,
      CographProof.distanceSymm tree v u]

theorem CographProof.leafCountPos (tree : Cotree) : 0 < tree.leafCount := by
  induction tree with
  | leaf => decide
  | branch label left right hl hr => exact Nat.add_pos_left hl right.leafCount

theorem CographProof.charpolySecondRoot (left right : Cotree) :
    (by classical exact ∃ x, IsSecondLargestRoot (distanceSignlessLaplacian (.branch true left right)).charpoly x) := by
  classical
  let tree := Cotree.branch true left right
  have hHerm := CographProof.matrixHermitian tree
  have hcard : 2 ≤ (distanceSignlessLaplacian tree).charpoly.roots.card := by
    rw [hHerm.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, CographProof.vertexCard]
    change 2 ≤ left.leafCount + right.leafCount
    have hl := CographProof.leafCountPos left
    have hr := CographProof.leafCountPos right
    omega
  exact CographProof.secondLargestReal _ hcard

open Matrix

theorem CographProof.detTwoPartUpdate {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (U : Matrix ι (Fin 2) K) (V : Matrix (Fin 2) ι K)
    (a b t c : K) (hA : IsUnit A.det)
    (hcompress : V * A⁻¹ * U = diagonal ![a, b]) :
    (A + U * (!![t, t-c; t-c, t] : Matrix (Fin 2) (Fin 2) K) * V).det =
      A.det * (1 - c^2 * a * b + t * (a + b + 2*c*a*b)) := by
  let H : Matrix (Fin 2) (Fin 2) K := !![t, t-c; t-c, t]
  change (A + U * H * V).det = _
  rw [Matrix.mul_assoc, Matrix.det_add_mul U (H * V) hA]
  have heq : H * V * A⁻¹ * U = H * (V * A⁻¹ * U) := by simp only [Matrix.mul_assoc]
  rw [heq, hcompress]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.one_apply, H]
  norm_num
  ring

open scoped BigOperators

def CographProof.allEntries {K ι κ : Type*} (t : K) : Matrix ι κ K :=
  fun _ _ => t

def CographProof.indicator {K ι κ : Type*} [Zero K] [One K] :
    Matrix (ι ⊕ κ) (Fin 2) K :=
  fun i j => match i with
    | .inl _ => if j = 0 then 1 else 0
    | .inr _ => if j = 1 then 1 else 0

theorem CographProof.indicatorProduct {K ι κ : Type*} [Field K]
    (H : Matrix (Fin 2) (Fin 2) K) :
    (indicator : Matrix (ι ⊕ κ) (Fin 2) K) * H * (indicator : Matrix (ι ⊕ κ) (Fin 2) K).transpose =
      fromBlocks (allEntries (H 0 0)) (allEntries (H 0 1))
        (allEntries (H 1 0)) (allEntries (H 1 1)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  cases i <;> cases j <;>
    simp [indicator, allEntries]

theorem CographProof.compress {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (A : Matrix ι ι K) (B : Matrix κ κ K) :
    let U : Matrix (ι ⊕ κ) (Fin 2) K := indicator
    U.transpose * fromBlocks A 0 0 B * U =
      diagonal ![(∑ i, ∑ j, A i j), (∑ i, ∑ j, B i j)] := by
  dsimp only
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;>
    norm_num [indicator, Matrix.diagonal_apply]
  all_goals exact Finset.sum_comm

theorem CographProof.detOnePartUpdate {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : IsUnit A.det) (t : K) :
    (A + allEntries t).det = A.det * (1 + t * (∑ i, ∑ j, A⁻¹ i j)) := by
  let U : Matrix ι Unit K := allEntries 1
  let V : Matrix Unit ι K := allEntries t
  have heq : U * V = allEntries t := by
    ext i j
    simp [U, V, allEntries, Matrix.mul_apply]
  rw [← heq, Matrix.det_add_mul U V hA]
  congr 1
  rw [Matrix.det_unique]
  simp [U, V, allEntries, Matrix.mul_apply, Matrix.add_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem CographProof.joinFromBlocks {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι K) (B : Matrix κ κ K) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (c t : K) :
    let a := ∑ i, ∑ j, A⁻¹ i j
    let b := ∑ i, ∑ j, B⁻¹ i j
    (fromBlocks (A + allEntries t) (allEntries (t-c))
      (allEntries (t-c)) (B + allEntries t)).det =
      A.det * B.det * (1 - c^2 * a * b + t * (a + b + 2*c*a*b)) := by
  dsimp only
  let M : Matrix (ι ⊕ κ) (ι ⊕ κ) K := fromBlocks A 0 0 B
  let U : Matrix (ι ⊕ κ) (Fin 2) K := indicator
  let H : Matrix (Fin 2) (Fin 2) K := !![t, t-c; t-c, t]
  have hdet : M.det = A.det * B.det := Matrix.det_fromBlocks_zero₂₁ A 0 B
  have hMinv : M⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp only [M, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, Matrix.nonsing_inv_mul A hA, Matrix.nonsing_inv_mul B hB,
      Matrix.fromBlocks_one]
  have hcompress : U.transpose * M⁻¹ * U =
      diagonal ![(∑ i, ∑ j, A⁻¹ i j), (∑ i, ∑ j, B⁻¹ i j)] := by
    rw [hMinv]
    exact compress A⁻¹ B⁻¹
  have hupdate :
      M + U * H * U.transpose = fromBlocks (A + allEntries t)
        (allEntries (t-c)) (allEntries (t-c)) (B + allEntries t) := by
    rw [show U * H * U.transpose = _ from indicatorProduct H]
    simp [M, H, Matrix.fromBlocks_add]
  rw [← hupdate]
  change (M + U * (!![t, t-c; t-c, t] : Matrix (Fin 2) (Fin 2) K) * U.transpose).det = _
  rw [detTwoPartUpdate M U U.transpose _ _ t c (hdet ▸ hA.mul hB) hcompress, hdet]

open MannaMandalTuraProblem146 Matrix Polynomial
open scoped BigOperators

noncomputable def CographProof.transmission (tree : Cotree) (u : tree.Vertex) : ℝ :=
  ∑ v : tree.Vertex, tree.distance u v

theorem CographProof.transmissionLeft (label : Bool) (left right : Cotree) (u : left.Vertex) :
    transmission (.branch label left right) (.inl u) =
      transmission left u + crossDistance label * (right.leafCount : ℝ) := by
  unfold transmission
  have hsplit : ∀ v : left.Vertex ⊕ right.Vertex,
      (Cotree.branch label left right).distance (Sum.inl u) v =
        Sum.elim (left.distance u) (fun _ => crossDistance label) v := by
    intro v
    cases v <;> rfl
  calc
    _ = ∑ v : left.Vertex ⊕ right.Vertex, Sum.elim (left.distance u) (fun _ => crossDistance label) v :=
      Finset.sum_congr rfl (fun v _ => hsplit v)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ v : left.Vertex, left.distance u v) + ∑ _ : right.Vertex, crossDistance label = _
      rw [Finset.sum_const, Finset.card_univ, CographProof.vertexCard, nsmul_eq_mul]
      ring

theorem CographProof.transmissionRight (label : Bool) (left right : Cotree) (u : right.Vertex) :
    transmission (.branch label left right) (.inr u) =
      transmission right u + crossDistance label * (left.leafCount : ℝ) := by
  unfold transmission
  have hsplit : ∀ v : left.Vertex ⊕ right.Vertex,
      (Cotree.branch label left right).distance (Sum.inr u) v =
        Sum.elim (fun _ => crossDistance label) (right.distance u) v := by
    intro v
    cases v <;> rfl
  calc
    _ = ∑ v : left.Vertex ⊕ right.Vertex, Sum.elim (fun _ => crossDistance label) (right.distance u) v :=
      Finset.sum_congr rfl (fun v _ => hsplit v)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ _ : left.Vertex, crossDistance label) + ∑ v : right.Vertex, right.distance u v = _
      rw [Finset.sum_const, Finset.card_univ, CographProof.vertexCard, nsmul_eq_mul]
      ring

noncomputable def CographProof.shifted (tree : Cotree) (s : ℝ) :
    Matrix tree.Vertex tree.Vertex (Polynomial ℝ) := by
  classical
  exact (distanceSignlessLaplacian tree + Matrix.diagonal (fun _ : tree.Vertex => s)).charmatrix

theorem CographProof.shiftedApply (tree : Cotree) (s : ℝ) (u v : tree.Vertex) :
    (by
      classical
      exact shifted tree s u v =
        ((if u = v then X - C (transmission tree u + s) else 0) - C (tree.distance u v))) := by
  classical
  unfold shifted distanceSignlessLaplacian
  rw [Matrix.charmatrix_apply]
  change (diagonal (fun _ : tree.Vertex => X)) u v -
    C (((diagonal (transmission tree)) u v + tree.distance u v) +
      (diagonal (fun _ : tree.Vertex => s)) u v) = _
  by_cases h : u = v
  · subst v
    simp [map_add]
    ring
  · simp [h]

theorem CographProof.shiftedBlocks (label : Bool) (left right : Cotree) (s : ℝ) :
    shifted (.branch label left right) s =
      fromBlocks (shifted left (s + crossDistance label * (right.leafCount : ℝ)))
        (allEntries (-C (crossDistance label))) (allEntries (-C (crossDistance label)))
        (shifted right (s + crossDistance label * (left.leafCount : ℝ))) := by
  classical
  apply Matrix.ext
  intro i j
  change left.Vertex ⊕ right.Vertex at i j
  cases i with
  | inl u =>
    cases j with
    | inl v =>
      change shifted (.branch label left right) s (.inl u) (.inl v) =
        shifted left (s + crossDistance label * (right.leafCount : ℝ)) u v
      erw [shiftedApply (.branch label left right) s (.inl u) (.inl v), shiftedApply, transmissionLeft]
      have hdist : (Cotree.branch label left right).distance (Sum.inl u) (Sum.inl v) =
          left.distance u v := rfl
      erw [hdist]
      by_cases h : u = v
      · subst v
        erw [ite_eq_left (rfl : ((Sum.inl u : (Cotree.branch label left right).Vertex) = Sum.inl u))]
        simp only [ite_true]
        rw [show transmission left u + crossDistance label * (right.leafCount : ℝ) + s =
            transmission left u + (s + crossDistance label * (right.leafCount : ℝ)) by ring]
      · have hsum : Sum.inl (β := right.Vertex) u ≠ Sum.inl v := fun he => h (Sum.inl.inj he)
        erw [ite_eq_right hsum, ite_eq_right h]
    | inr v =>
      change shifted (.branch label left right) s (.inl u) (.inr v) = -C (crossDistance label)
      erw [shiftedApply (.branch label left right) s (.inl u) (.inr v)]
      have hsum : (Sum.inl u : left.Vertex ⊕ right.Vertex) ≠ Sum.inr v := Sum.inl_ne_inr
      erw [ite_eq_right hsum, zero_sub]
      rfl
  | inr u =>
    cases j with
    | inl v =>
      change shifted (.branch label left right) s (.inr u) (.inl v) = -C (crossDistance label)
      erw [shiftedApply (.branch label left right) s (.inr u) (.inl v)]
      have hsum : (Sum.inr u : left.Vertex ⊕ right.Vertex) ≠ Sum.inl v := Sum.inr_ne_inl
      erw [ite_eq_right hsum, zero_sub]
      rfl
    | inr v =>
      change shifted (.branch label left right) s (.inr u) (.inr v) =
        shifted right (s + crossDistance label * (left.leafCount : ℝ)) u v
      erw [shiftedApply (.branch label left right) s (.inr u) (.inr v), shiftedApply, transmissionRight]
      have hdist : (Cotree.branch label left right).distance (Sum.inr u) (Sum.inr v) =
          right.distance u v := rfl
      erw [hdist]
      by_cases h : u = v
      · subst v
        erw [ite_eq_left (rfl : ((Sum.inr u : (Cotree.branch label left right).Vertex) = Sum.inr u))]
        simp only [ite_true]
        rw [show transmission right u + crossDistance label * (left.leafCount : ℝ) + s =
            transmission right u + (s + crossDistance label * (left.leafCount : ℝ)) by ring]
      · have hsum : Sum.inr (α := left.Vertex) u ≠ Sum.inr v := fun he => h (Sum.inr.inj he)
        erw [ite_eq_right hsum, ite_eq_right h]

open MannaMandalTuraProblem146 Matrix Polynomial
open scoped BigOperators

noncomputable def CographProof.intoRat : Polynomial ℝ →+* RatFunc ℝ := algebraMap _ _

noncomputable def CographProof.ratShifted (tree : Cotree) (s : ℝ) :
    Matrix tree.Vertex tree.Vertex (RatFunc ℝ) :=
  (shifted tree s).map intoRat

theorem CographProof.ratShiftedDet (tree : Cotree) (s : ℝ) :
    (by
      classical
      exact (ratShifted tree s).det =
        intoRat (distanceSignlessLaplacian tree + Matrix.diagonal (fun _ : tree.Vertex => s)).charpoly) := by
  classical
  exact (RingHom.map_det _ _).symm

theorem CographProof.ratShiftedUnit (tree : Cotree) (s : ℝ) :
    (by classical exact IsUnit (ratShifted tree s).det) := by
  classical
  rw [ratShiftedDet, isUnit_iff_ne_zero, intoRat, map_ne_zero_iff _ (RatFunc.algebraMap_injective ℝ)]
  exact (Matrix.charpoly_monic _).ne_zero

theorem CographProof.ratShiftedBlocks (label : Bool) (left right : Cotree) (s : ℝ) (t : RatFunc ℝ) :
    ratShifted (.branch label left right) s + allEntries t =
      fromBlocks (ratShifted left (s + crossDistance label * (right.leafCount : ℝ)) + allEntries t)
        (allEntries (t - intoRat (C (crossDistance label))))
        (allEntries (t - intoRat (C (crossDistance label))))
        (ratShifted right (s + crossDistance label * (left.leafCount : ℝ)) + allEntries t) := by
  unfold ratShifted
  have hm := congrArg
    (fun M : Matrix (Cotree.branch label left right).Vertex
      (Cotree.branch label left right).Vertex (Polynomial ℝ) =>
        M.map intoRat + allEntries t)
    (shiftedBlocks label left right s)
  refine hm.trans ?_
  let L := shifted left (s + crossDistance label * (right.leafCount : ℝ))
  let R := shifted right (s + crossDistance label * (left.leafCount : ℝ))
  let d := C (crossDistance label)
  change (fromBlocks L (allEntries (-d)) (allEntries (-d)) R).map intoRat +
      (allEntries t : Matrix (left.Vertex ⊕ right.Vertex) (left.Vertex ⊕ right.Vertex) (RatFunc ℝ)) = _
  rw [Matrix.fromBlocks_map]
  have hont : (allEntries t : Matrix (left.Vertex ⊕ right.Vertex)
      (left.Vertex ⊕ right.Vertex) (RatFunc ℝ)) =
      fromBlocks (allEntries t) (allEntries t) (allEntries t) (allEntries t) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hont, fromBlocks_add]
  congr 1 <;> ext i j <;> simp [Matrix.add_apply, allEntries, sub_eq_add_neg, add_comm, d]

theorem CographProof.detChoice {ι K : Type*} [Fintype ι] [CommRing K]
    (d₁ d₂ : DecidableEq ι) (M : Matrix ι ι K) :
    @Matrix.det ι d₁ _ K _ M = @Matrix.det ι d₂ _ K _ M := by
  rw [Subsingleton.elim d₁ d₂]

theorem CographProof.recurrence (tree : Cotree) (s : ℝ) (t : RatFunc ℝ) :
    (by
      classical
      exact (ratShifted tree s + allEntries t).det =
        intoRat (tree.polynomials s).1 + t * intoRat (tree.polynomials s).2) := by
  classical
  induction tree generalizing s t with
  | leaf =>
    let leafUnique : Unique Cotree.leaf.Vertex := (inferInstance : Unique Unit)
    erw [@Matrix.det_unique _ _ _ leafUnique]
    unfold ratShifted
    simp [Matrix.add_apply, allEntries, shiftedApply, Cotree.distance, Cotree.polynomials,
      transmission]
  | branch label left right hl hr =>
    let c := crossDistance label
    let lshift := s + c * (right.leafCount : ℝ)
    let rshift := s + c * (left.leafCount : ℝ)
    let A := ratShifted left lshift
    let B := ratShifted right rshift
    let a := ∑ i, ∑ j, A⁻¹ i j
    let b := ∑ i, ∑ j, B⁻¹ i j
    have hA := ratShiftedUnit left lshift
    have hB := ratShiftedUnit right rshift
    have hAl := hl lshift 0
    have hBr := hr rshift 0
    simp only [show (allEntries 0 : Matrix left.Vertex left.Vertex (RatFunc ℝ)) = 0 from rfl,
      show (allEntries 0 : Matrix right.Vertex right.Vertex (RatFunc ℝ)) = 0 from rfl,
      add_zero, zero_mul] at hAl hBr
    have hAsum : intoRat (left.polynomials lshift).2 = A.det * a := by
      have h := hl lshift 1
      change (A + allEntries 1).det = _ at h
      rw [detOnePartUpdate A hA, one_mul, mul_add, mul_one, ← hAl, one_mul] at h
      exact (add_left_cancel h).symm
    have hBsum : intoRat (right.polynomials rshift).2 = B.det * b := by
      have h := hr rshift 1
      change (B + allEntries 1).det = _ at h
      rw [detOnePartUpdate B hB, one_mul, mul_add, mul_one, ← hBr, one_mul] at h
      exact (add_left_cancel h).symm
    have hchange := congrArg
      (fun M : Matrix (Cotree.branch label left right).Vertex
        (Cotree.branch label left right).Vertex (RatFunc ℝ) => M.det)
      (ratShiftedBlocks label left right s t)
    refine hchange.trans ?_
    have hcalc := joinFromBlocks A B hA hB (intoRat (C c)) t
    have middle :
        (fromBlocks (A + allEntries t) (allEntries (t - intoRat (C c)))
          (allEntries (t - intoRat (C c))) (B + allEntries t)).det =
        A.det * B.det * (1 - intoRat (C c)^2 * a * b + t * (a + b + 2*intoRat (C c)*a*b)) :=
      hcalc
    refine (detChoice (Classical.decEq (left.Vertex ⊕ right.Vertex)) inferInstance _).trans ?_
    refine middle.trans ?_
    change _ = intoRat
      ((left.polynomials lshift).1 * (right.polynomials rshift).1 -
        C (c^2) * (left.polynomials lshift).2 * (right.polynomials rshift).2) +
      t * intoRat ((left.polynomials lshift).2 * (right.polynomials rshift).1 +
        (left.polynomials lshift).1 * (right.polynomials rshift).2 +
        C (2*c) * (left.polynomials lshift).2 * (right.polynomials rshift).2)
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [← hAl, ← hBr, hAsum, hBsum]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro left right
  let tree := Cotree.branch true left right
  have h := CographProof.recurrence tree 0 0
  have hzero : CographProof.allEntries 0 =
      (0 : Matrix tree.Vertex tree.Vertex (RatFunc ℝ)) := rfl
  simp only [hzero, add_zero, zero_mul, CographProof.ratShiftedDet, Matrix.diagonal_zero] at h
  have heq := RatFunc.algebraMap_injective ℝ h
  obtain ⟨x, hx⟩ := CographProof.charpolySecondRoot left right
  exact ⟨x, heq ▸ hx, hx⟩
