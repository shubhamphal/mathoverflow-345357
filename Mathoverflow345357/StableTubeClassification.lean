module

public import Mathoverflow345357.DefsAndCartan

/-!
# Algebraic classification and Cartan spectrum of split stable tubes

Supporting module for `Mathoverflow345357` (MathOverflow 345357, asked by Mare on
November 6, 2019). Establishes the complete pure-algebraic classification of great and
unimodular-great split stable tubes, the transfer-matrix determinant formula, the
Loewy-3 Cartan determinant spectrum, and the sporadic basic NCR counts (Section 5).
-/

@[expose] public section

namespace Mathoverflow345357

universe u

/-! ## Section 5. Complete pure-algebraic stable-tube classification and Cartan spectrum -/

/-- Starting index of the maximal contiguous downward run ending at `l : ℕ` for `p : ℕ → Bool`. -/
def runStart (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | l + 1 => if p l then runStart p l else l + 1

private lemma runStart_le (p : ℕ → Bool) : ∀ l : ℕ, runStart p l ≤ l
  | 0 => le_rfl
  | l + 1 => by
      simp only [runStart]
      by_cases h : p l = true
      · rw [if_pos h]; exact (runStart_le p l).trans (Nat.le_succ l)
      · rw [if_neg h]

private lemma runStart_mem (p : ℕ → Bool) :
    ∀ {l k : ℕ}, runStart p l ≤ k → k < l → p k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | l + 1, k, hsk, hkl => by
      simp only [runStart] at hsk
      by_cases hl : p l = true
      · rw [if_pos hl] at hsk
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkl) with rfl | hlt
        · exact hl
        · exact runStart_mem p hsk hlt
      · rw [if_neg hl] at hsk; omega

private lemma runStart_prev_false (p : ℕ → Bool) :
    ∀ {l : ℕ}, 0 < runStart p l → p (runStart p l - 1) = false
  | 0, hp => absurd hp (lt_irrefl 0)
  | l + 1, hp => by
      simp only [runStart] at hp ⊢
      by_cases hl : p l = true
      · rw [if_pos hl] at hp ⊢; exact runStart_prev_false p hp
      · rw [if_neg hl]; exact Bool.eq_false_iff.mpr hl

/-- Boolean complement indicator of slice `i` (`true` iff `(i, l) ∉ S` and `l < h`). -/
noncomputable def compSlice {e h : ℕ} (S : Finset (Fin e × Fin h)) (i : Fin e)
    (l : ℕ) : Bool := by
  classical
  exact if hl : l < h then (if (i, ⟨l, hl⟩) ∉ S then true else false) else false

/-- Slice transfer matrix `φ_h(p) : Matrix (Fin h) (Fin h) ℤ`: row `l` is `0` when `p l = false`
and `-e_{runStart p l} + [l + 1 < h] e_{l + 1}` when `p l = true`. -/
def sliceTransfer (h : ℕ) (p : ℕ → Bool) : Matrix (Fin h) (Fin h) ℤ :=
  Matrix.of fun l r =>
    if p l.1 then
      (if r.1 + 1 = l.1 + 2 then (1 : ℤ) else 0) - (if r.1 = runStart p l.1 then 1 else 0)
    else 0

/-- Prefix product `φ_h(p (k - 1)) * ⋯ * φ_h(p 0)` of slice transfer matrices. -/
def transferPrefix (h : ℕ) (p : ℕ → ℕ → Bool) : ℕ → Matrix (Fin h) (Fin h) ℤ
  | 0 => 1
  | k + 1 => sliceTransfer h (p k) * transferPrefix h p k

/-- Full cyclic transfer matrix `P_S = φ_h(T_{e - 1}) * ⋯ * φ_h(T_0)` of `Sᶜ`. -/
noncomputable def tubeTransfer (e h : ℕ) (he : 0 < e) (S : Finset (Fin e × Fin h)) :
    Matrix (Fin h) (Fin h) ℤ :=
  transferPrefix h (fun k => compSlice S ⟨k % e, Nat.mod_lt _ he⟩) e

/-- Cyclic Schur-complement identity: for every `e ≥ 1`, `h ≥ 0`, and `S ⊆ Fin e × Fin h`,
`det ((stableMeshMatrix e h)|_{Sᶜ}) = det (1 - tubeTransfer e h he S)`. -/
lemma stableMesh_minor_eq_transfer_det {e h : ℕ} (he : 0 < e)
    (S : Finset (Fin e × Fin h)) :
    ((stableMeshMatrix e h).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
      (1 - tubeTransfer e h he S).det := by
  classical
  let p : Fin e → ℕ → Bool := compSlice S
  have hp_iff : ∀ (i : Fin e) (l : Fin h), p i l.1 = true ↔ (i, l) ∉ S := fun i l => by
    simp [p, compSlice, l.2]
  -- Embed `(stableMeshMatrix e h)|_{Sᶜ}` into `Fin e × Fin h` with `1` on `S`:
  let Mext : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ :=
    Matrix.of fun u w =>
      if u ∉ S then
        if w ∉ S then stableMeshMatrix e h u w else 0
      else
        if w = u then 1 else 0
  have hdet_ext : ((stableMeshMatrix e h).submatrix
      (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = Mext.det := by
    let α := {u : Fin e × Fin h // u ∉ S}
    let β := {u : Fin e × Fin h // u ∈ S}
    let σ : α ⊕ β ≃ Fin e × Fin h :=
      { toFun := fun z => match z with | Sum.inl a => a.1 | Sum.inr b => b.1
        invFun := fun u => if hu : u ∈ S then Sum.inr ⟨u, hu⟩ else Sum.inl ⟨u, hu⟩
        left_inv := fun z => by
          rcases z with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact dif_neg hu
          · exact dif_pos hu
        right_inv := fun u => by by_cases hu : u ∈ S <;> simp [hu] }
    rw [← Matrix.det_submatrix_equiv_self σ Mext]
    have hblk : Mext.submatrix σ σ = Matrix.fromBlocks
        ((stableMeshMatrix e h).submatrix Subtype.val Subtype.val) 0 0 1 := by
      ext x y; rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩
      · simp [Mext, σ, hu, hw]
      · simp [Mext, σ, hu, hw]
      · have hne : w ≠ u := fun h => hw (h ▸ hu)
        simp [Mext, σ, hu, hne]
      · change Mext u w = (1 : Matrix β β ℤ) ⟨u, hu⟩ ⟨w, hw⟩
        simp only [Mext, Matrix.of_apply, Matrix.one_apply]
        rw [if_neg (not_not.mpr hu)]
        by_cases h : (⟨u, hu⟩ : β) = ⟨w, hw⟩
        · cases h; simp
        · have hne : w ≠ u := fun he => h (Subtype.ext he.symm)
          simp [h, hne]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  -- Left-multiply each slice `i` by the lower-unitriangular inverse `Linv i` of its diagonal block.
  let Linv : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ :=
    Matrix.of fun u w =>
      if w.1 = u.1 then
        if p u.1 u.2.1 then
          if runStart (p u.1) u.2.1 ≤ w.2.1 ∧ w.2.1 ≤ u.2.1 then 1 else 0
        else
          if w.2 = u.2 then 1 else 0
      else 0
  have hLinv_det : Linv.det = 1 := by
    let ord : Fin (e * h) ≃ Fin e × Fin h := finProdFinEquiv.symm
    rw [← Matrix.det_submatrix_equiv_self ord Linv]
    refine (Matrix.det_of_isLowerTriangular (M := Linv.submatrix ord ord) ?_).trans
      (Finset.prod_eq_one fun t _ => ?_)
    · intro a b hab
      change Linv (ord a) (ord b) = 0
      simp only [Linv, Matrix.of_apply]
      by_cases h1 : (ord b).1 = (ord a).1
      · rw [if_pos h1]
        have hlt2 : (ord a).2.1 < (ord b).2.1 := by
          have hfp : ∀ q : Fin e × Fin h, (finProdFinEquiv q).1 = q.1.1 * h + q.2.1 :=
            fun q => by simp [finProdFinEquiv, mul_comm, add_comm]
          have ha : a.1 = (ord a).1.1 * h + (ord a).2.1 := by
            rw [← hfp (ord a)]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply a).symm
          have hb : b.1 = (ord b).1.1 * h + (ord b).2.1 := by
            rw [← hfp (ord b)]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply b).symm
          have hab' : a.1 < b.1 := hab
          rw [h1] at hb; omega
        have hne2 : (ord b).2 ≠ (ord a).2 := fun h => by rw [h] at hlt2; omega
        by_cases hp0 : p (ord a).1 (ord a).2.1 = true
        · rw [if_pos hp0, if_neg (by omega)]
        · rw [if_neg hp0, if_neg hne2]
      · rw [if_neg h1]
    · change Linv (ord t) (ord t) = 1
      simp only [Linv, Matrix.of_apply, ↓reduceIte]
      by_cases hp0 : p (ord t).1 (ord t).2.1 = true
      · rw [if_pos hp0, if_pos ⟨runStart_le _ _, le_rfl⟩]
      · simp [hp0]
  -- Also absorb columns in `S`: let `Nmat` have `1` on diagonal and `-sliceTransfer h (p i)` in
  -- block `(i, i - 1)`. Notice `(Linv * Mext) u w = Nmat u w` whenever `w ∉ S`, and for `w ∈ S`
  -- row `w` of `Linv * Mext` is `e_w^T`, so `det (Linv * Mext) = det Nmat`
  let Nmat : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ :=
    Matrix.of fun u w =>
      (if w = u then (1 : ℤ) else 0) -
      (if (w.1.1 + 1) % e = u.1.1 then sliceTransfer h (p u.1) u.2 w.2 else 0)
  have hLM_entry : ∀ u w : Fin e × Fin h,
      (Linv * Mext) u w = if u ∈ S then (if w = u then 1 else 0)
        else if w ∉ S then Nmat u w else 0 := by
    intro u w
    by_cases hu : u ∈ S
    · have hpu : p u.1 u.2.1 = false :=
        Bool.eq_false_iff.mpr fun ht => ((hp_iff u.1 u.2).mp ht) hu
      rw [if_pos hu, Matrix.mul_apply, Finset.sum_eq_single u
        (fun z _ hzu => by
          have hz0 : Linv u z = 0 := by
            simp only [Linv, Matrix.of_apply, hpu, Bool.false_eq_true, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd (Prod.ext h1 h2) hzu
            · rfl
            · rfl
          rw [hz0, zero_mul])
        (fun h => absurd (Finset.mem_univ u) h)]
      have h1 : Linv u u = 1 := by simp [Linv, hpu]
      rw [h1, one_mul]; simp [Mext, hu]
    · have hpu : p u.1 u.2.1 = true := (hp_iff u.1 u.2).mpr hu
      rw [if_neg hu]
      let s := runStart (p u.1) u.2.1
      have hsle : s ≤ u.2.1 := runStart_le (p u.1) u.2.1
      have hrun_notS : ∀ z : Fin h, s ≤ z.1 → z.1 ≤ u.2.1 → (u.1, z) ∉ S := fun z h1 h2 => by
        rcases eq_or_lt_of_le h2 with heq | hlt
        · rwa [show z = u.2 from Fin.ext heq]
        · exact (hp_iff u.1 z).mp (runStart_mem (p u.1) h1 hlt)
      by_cases hw : w ∈ S
      · rw [if_neg (not_not.mpr hw), Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : z.1 = u.1
        · by_cases h2 : s ≤ z.2.1 ∧ z.2.1 ≤ u.2.1
          · have hzS : z ∉ S := by rw [← Prod.eta z, h1]; exact hrun_notS z.2 h2.1 h2.2
            have hm0 : Mext z w = 0 := by simp [Mext, hzS, hw]
            rw [hm0, mul_zero]
          · have hl0 : Linv u z = 0 := by
              simp only [Linv, Matrix.of_apply, h1, hpu, ↓reduceIte]; exact if_neg h2
            rw [hl0, zero_mul]
        · have hl0 : Linv u z = 0 := by simp [Linv, h1]
          rw [hl0, zero_mul]
      · rw [if_pos hw, Matrix.mul_apply]
        have hsum_slice : (∑ z : Fin e × Fin h, Linv u z * Mext z w) =
            ∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
              stableMeshMatrix e h (u.1, k) w := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1
            (fun j _ hju => Finset.sum_eq_zero fun k _ => by simp [Linv, hju])
            (fun h => absurd (Finset.mem_univ u.1) h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : s ≤ k.1 ∧ k.1 ≤ u.2.1
          · have hkS : (u.1, k) ∉ S := hrun_notS k hk.1 hk.2
            change Linv u (u.1, k) * Mext (u.1, k) w = _
            rw [if_pos hk]
            have hl1 : Linv u (u.1, k) = 1 := by
              simp only [Linv, Matrix.of_apply, ↓reduceIte, hpu]; exact if_pos hk
            have hm1 : Mext (u.1, k) w = stableMeshMatrix e h (u.1, k) w := by
              simp only [Mext, Matrix.of_apply, hkS, hw, not_false_eq_true, ↓reduceIte]
            rw [hl1, hm1]
          · rw [if_neg hk]
            have hl0 : Linv u (u.1, k) = 0 := by
              simp only [Linv, Matrix.of_apply, ↓reduceIte, hpu]; exact if_neg hk
            rw [hl0, zero_mul, zero_mul]
        rw [hsum_slice]
        -- Split `stableMeshMatrix` into same-slice part (`w.1 = u.1`) and prev-slice part.
        have hsplit : ∀ k : Fin h, stableMeshMatrix e h (u.1, k) w =
            ((if w.1 = u.1 ∧ w.2.1 = k.1 then (1 : ℤ) else 0) -
              (if w.1 = u.1 ∧ w.2.1 + 1 = k.1 then 1 else 0)) +
            ((if (w.1.1 + 1) % e = u.1.1 ∧ w.2.1 = k.1 then 1 else 0) -
              (if (w.1.1 + 1) % e = u.1.1 ∧ w.2.1 = k.1 + 1 then 1 else 0)) := fun k => by
          simp only [stableMeshMatrix, Matrix.of_apply, Prod.ext_iff, Fin.ext_iff]; abel
        have htele : ∀ (q : ℕ → ℤ),
            (∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
              (q k.1 - q (k.1 + 1))) = q s - q (u.2.1 + 1) := fun q => by
          have hfin : (∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
              (q k.1 - q (k.1 + 1))) = ∑ m ∈ Finset.Icc s u.2.1, (q m - q (m + 1)) := by
            simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun m hm => ⟨m, lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 u.2.2⟩)
              (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩)
              (fun _ _ _ _ h => congrArg Fin.val h)
              (fun k hk => ⟨k.1, Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2, Fin.eta k k.2⟩)
              (fun m _ => by simp)
          rw [hfin]
          have hrg : ∀ d : ℕ, ∑ m ∈ Finset.Icc s (s + d), (q m - q (m + 1)) =
              q s - q (s + d + 1) := by
            intro d; induction d with
            | zero => simp
            | succ d ih =>
              have hins : Finset.Icc s (s + (d + 1)) =
                  insert (s + d + 1) (Finset.Icc s (s + d)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hins, Finset.sum_insert (by simp), ih, ← add_assoc]; abel
          simpa [show s + (u.2.1 - s) = u.2.1 by omega,
            show s + (u.2.1 - s) + 1 = u.2.1 + 1 by omega] using hrg (u.2.1 - s)
        simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
        have hpart1 : (∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
            ((if w.1 = u.1 ∧ w.2.1 = k.1 then 1 else 0) -
              (if w.1 = u.1 ∧ w.2.1 + 1 = k.1 then 1 else 0))) =
            if w = u then 1 else 0 := by
          have hrw : ∀ k : Fin h,
              ((if w.1 = u.1 ∧ w.2.1 = k.1 then (1 : ℤ) else 0) -
                (if w.1 = u.1 ∧ w.2.1 + 1 = k.1 then 1 else 0)) =
              (fun m => if w.1 = u.1 ∧ w.2.1 + 1 = m then (-1 : ℤ) else 0) k.1 -
              (fun m => if w.1 = u.1 ∧ w.2.1 + 1 = m then (-1 : ℤ) else 0) (k.1 + 1) := by
            intro k; dsimp only
            by_cases hw1 : w.1 = u.1
            · by_cases hwk : w.2.1 = k.1
              · have hwe : w = (u.1, k) := Prod.ext hw1 (Fin.ext hwk)
                simp [hwe]
              · have hn1 : w.2.1 ≠ k.1 := hwk
                have hn2 : w.2.1 + 1 ≠ k.1 + 1 := fun h => hwk (Nat.succ.inj h)
                have hf1 : ¬ (w.1 = u.1 ∧ w.2.1 = k.1) := fun h => hn1 h.2
                have hf2 : ¬ (w.1 = u.1 ∧ w.2.1 + 1 = k.1 + 1) := fun h => hn2 h.2
                rw [if_neg hf1, if_neg hf2]
                by_cases h1 : w.2.1 + 1 = k.1 <;> simp [hw1, h1]
            · simp [hw1]
          have hrw' : (∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
              ((if w.1 = u.1 ∧ w.2.1 = k.1 then 1 else 0) -
               (if w.1 = u.1 ∧ w.2.1 + 1 = k.1 then 1 else 0))) =
              (if w.1 = u.1 ∧ w.2.1 + 1 = s then (-1 : ℤ) else 0) -
              (if w.1 = u.1 ∧ w.2.1 + 1 = u.2.1 + 1 then (-1 : ℤ) else 0) :=
            (Finset.sum_congr rfl fun k _ => by rw [hrw k]).trans
              (htele fun m => if w.1 = u.1 ∧ w.2.1 + 1 = m then (-1 : ℤ) else 0)
          rw [hrw']
          have hfirst : ¬ (w.1 = u.1 ∧ w.2.1 + 1 = s) := by
            rintro ⟨hw1, hws⟩
            have hsp : 0 < s := by omega
            have hpf := runStart_prev_false (p u.1) hsp
            have hpt : p u.1 (s - 1) = true := by
              rw [show s - 1 = w.2.1 by omega]; exact (hp_iff u.1 w.2).mpr (hw1 ▸ hw)
            rw [hpt] at hpf; exact Bool.noConfusion hpf
          rw [if_neg hfirst, zero_sub]
          have hiff : (w.1 = u.1 ∧ w.2.1 + 1 = u.2.1 + 1) ↔ w = u := by
            rw [Prod.ext_iff, Fin.ext_iff]; omega
          by_cases hwu : w = u
          · rw [if_pos (hiff.mpr hwu), if_pos hwu, neg_neg]
          · rw [if_neg (mt hiff.mp hwu), if_neg hwu, neg_zero]
        have hpart2 : (∑ k : Fin h, (if s ≤ k.1 ∧ k.1 ≤ u.2.1 then (1 : ℤ) else 0) *
            ((if (w.1.1 + 1) % e = u.1.1 ∧ w.2.1 = k.1 then 1 else 0) -
              (if (w.1.1 + 1) % e = u.1.1 ∧ w.2.1 = k.1 + 1 then 1 else 0))) =
            -(if (w.1.1 + 1) % e = u.1.1 then sliceTransfer h (p u.1) u.2 w.2 else 0) := by
          rw [htele (fun m => if (w.1.1 + 1) % e = u.1.1 ∧ w.2.1 = m then (1 : ℤ) else 0)]
          by_cases hprev : (w.1.1 + 1) % e = u.1.1
          · simp only [hprev, true_and, ↓reduceIte, sliceTransfer, Matrix.of_apply, hpu, s]
            by_cases hwu : w.2.1 = u.2.1 + 1
            · simp only [hwu, ↓reduceIte]; split_ifs <;> omega
            · simp only [hwu, show w.2.1 + 1 ≠ u.2.1 + 2 by omega, ↓reduceIte]
              split_ifs <;> omega
          · simp [hprev]
        rw [hpart1, hpart2]; simp only [Nmat, Matrix.of_apply]; abel
  have hLM_det : (Linv * Mext).det = Nmat.det := by
    let α := {u : Fin e × Fin h // u ∉ S}
    let β := {u : Fin e × Fin h // u ∈ S}
    let σ : α ⊕ β ≃ Fin e × Fin h :=
      { toFun := fun z => match z with | Sum.inl a => a.1 | Sum.inr b => b.1
        invFun := fun u => if hu : u ∈ S then Sum.inr ⟨u, hu⟩ else Sum.inl ⟨u, hu⟩
        left_inv := fun z => by
          rcases z with ⟨u, hu⟩ | ⟨u, hu⟩; exacts [dif_neg hu, dif_pos hu]
        right_inv := fun u => by by_cases hu : u ∈ S <;> simp [hu] }
    rw [← Matrix.det_submatrix_equiv_self σ (Linv * Mext),
      ← Matrix.det_submatrix_equiv_self σ Nmat]
    let A₁₁ : Matrix α α ℤ := Nmat.submatrix Subtype.val Subtype.val
    let A₁₂ : Matrix α β ℤ := Matrix.of fun a b => Nmat a.1 b.1
    have hb1 : (Linv * Mext).submatrix σ σ = Matrix.fromBlocks A₁₁ 0 0 1 := by
      ext x y; rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩
      · simp [σ, hLM_entry, hu, hw, A₁₁]
      · simp [σ, hLM_entry, hu, hw]
      · have hne : w ≠ u := fun h => hw (h ▸ hu)
        simp [σ, hLM_entry, hu, hne]
      · change (Linv * Mext) u w = (1 : Matrix β β ℤ) ⟨u, hu⟩ ⟨w, hw⟩
        rw [hLM_entry, if_pos hu, Matrix.one_apply]
        by_cases h : u = w
        · cases h; simp
        · simp [h, Ne.symm h, Subtype.ext_iff]
    have hb2 : Nmat.submatrix σ σ = Matrix.fromBlocks A₁₁ A₁₂ 0 1 := by
      ext x y; rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩
      · rfl
      · rfl
      · have hpu : p u.1 u.2.1 = false :=
          Bool.eq_false_iff.mpr fun ht => ((hp_iff u.1 u.2).mp ht) hu
        have hne : w ≠ u := fun h => hw (h ▸ hu)
        simp [σ, Nmat, sliceTransfer, hpu, hne]
      · have hpu : p u.1 u.2.1 = false :=
          Bool.eq_false_iff.mpr fun ht => ((hp_iff u.1 u.2).mp ht) hu
        change Nmat u w = (1 : Matrix β β ℤ) ⟨u, hu⟩ ⟨w, hw⟩
        simp only [Nmat, Matrix.of_apply, sliceTransfer, Matrix.one_apply, hpu,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h : u = w
        · cases h; simp
        · simp [h, Ne.symm h, Subtype.ext_iff]
    rw [hb1, hb2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  -- Eliminate slices `0, 1, ..., e - 2` of `Nmat` via lower-unitriangular block matrix `Elim`:
  -- `Nmat * Elim` is block upper-triangular with `1` on slices `< e - 1` and `1 - P_S` on `0`
  have hN_det : Nmat.det = (1 - tubeTransfer e h he S).det := by
    let pf : ℕ → Matrix (Fin h) (Fin h) ℤ :=
      transferPrefix h (fun k => p ⟨k % e, Nat.mod_lt _ he⟩)
    let last : Fin e := ⟨e - 1, by omega⟩
    let E2 : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ :=
      Matrix.of fun u w =>
        if w.1 = last then
          (if u.1 = last then (1 : Matrix (Fin h) (Fin h) ℤ) else pf (u.1.1 + 1)) u.2 w.2
        else
          if w = u then 1 else 0
    have hE2_det : E2.det = 1 := by
      let ord : Fin (e * h) ≃ Fin e × Fin h := finProdFinEquiv.symm
      rw [← Matrix.det_submatrix_equiv_self ord E2]
      refine (Matrix.det_of_isUpperTriangular (M := E2.submatrix ord ord) ?_).trans
        (Finset.prod_eq_one fun t _ => ?_)
      · intro a b hba
        change E2 (ord a) (ord b) = 0
        have hfp : ∀ q : Fin e × Fin h, (finProdFinEquiv q).1 = q.1.1 * h + q.2.1 :=
          fun q => by simp [finProdFinEquiv, mul_comm, add_comm]
        have ha : a.1 = (ord a).1.1 * h + (ord a).2.1 :=
          (congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)).symm.trans (hfp (ord a))
        have hb : b.1 = (ord b).1.1 * h + (ord b).2.1 :=
          (congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)).symm.trans (hfp (ord b))
        have hba' : b.1 < a.1 := hba
        simp only [E2, Matrix.of_apply]
        by_cases hbl : (ord b).1 = last
        · rw [if_pos hbl]
          have hal : (ord a).1 = last := Fin.ext (by
            dsimp only [last]; by_contra hlt
            have h1 : (ord a).1.1 + 1 ≤ e - 1 := by have := (ord a).1.2; omega
            have h2 : ((ord a).1.1 + 1) * h ≤ (e - 1) * h := Nat.mul_le_mul_right h h1
            have h3 : (ord b).1.1 = e - 1 := congrArg Fin.val hbl
            have h4 := (ord a).2.2; rw [add_mul, one_mul] at h2; rw [h3] at hb
            linarith)
          rw [if_pos hal, Matrix.one_apply, if_neg]
          intro h2; have : a.1 = b.1 := by rw [ha, hb, hal, hbl, h2]
          omega
        · rw [if_neg hbl, if_neg]
          intro heq; have : a.1 = b.1 := by rw [ha, hb, heq]
          omega
      · change E2 (ord t) (ord t) = 1
        simp only [E2, Matrix.of_apply]
        by_cases hl : (ord t).1 = last <;> simp [hl]
    have hNE2 : ∀ u w : Fin e × Fin h, (Nmat * E2) u w =
        if w.1 = last then
          if u.1 = last then (1 - pf e) u.2 w.2 else 0
        else Nmat u w := by
      intro u w
      by_cases hwl : w.1 = last
      · rw [if_pos hwl, Matrix.mul_apply]
        let prev : Fin e := ⟨(u.1.1 + e - 1) % e, Nat.mod_lt _ he⟩
        have hprev_iff : ∀ j : Fin e, (j.1 + 1) % e = u.1.1 ↔ j = prev := fun j => by
          rw [Fin.ext_iff]; dsimp only [prev]
          by_cases hu0 : u.1.1 = 0
          · rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega : e - 1 < e)]
            constructor
            · intro hj
              by_cases hje : j.1 + 1 = e
              · omega
              · have := Nat.mod_eq_of_lt (show j.1 + 1 < e by have := j.2; omega); omega
            · intro hj; rw [hj, show e - 1 + 1 = e by omega, Nat.mod_self]
          · have hlt' : u.1.1 - 1 < e := by have := u.1.2; omega
            rw [show u.1.1 + e - 1 = (u.1.1 - 1) + e by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hlt']
            refine ⟨fun hj => ?_, fun hj => by
              rw [hj, show u.1.1 - 1 + 1 = u.1.1 by omega, Nat.mod_eq_of_lt u.1.2]⟩
            by_cases hje : j.1 + 1 = e
            · rw [hje, Nat.mod_self] at hj; omega
            · rw [Nat.mod_eq_of_lt (show j.1 + 1 < e by have := j.2; omega)] at hj; omega
        let blk : Fin e → Matrix (Fin h) (Fin h) ℤ := fun j =>
          if j = last then 1 else pf (j.1 + 1)
        have hcalc : (∑ z : Fin e × Fin h, Nmat u z * E2 z w) =
            blk u.1 u.2 w.2 - (sliceTransfer h (p u.1) * blk prev) u.2 w.2 := by
          simp only [Nmat, E2, Matrix.of_apply, hwl, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single u (fun z _ hzu => by simp [hzu])
              (fun h => absurd (Finset.mem_univ u) h)]; simp [blk]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single prev
              (fun j _ hjp => Finset.sum_eq_zero fun k _ => by
                rw [if_neg (mt (hprev_iff j).mp hjp), zero_mul])
              (fun h => absurd (Finset.mem_univ prev) h)]
            simp only [(hprev_iff prev).mpr rfl, ↓reduceIte, Matrix.mul_apply, blk]
        rw [hcalc]
        have hmul_prev : sliceTransfer h (p u.1) * blk prev = pf (u.1.1 + 1) := by
          by_cases hu0 : u.1.1 = 0
          · have hpl : prev = last := Fin.ext (by
              dsimp [prev, last]; rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)])
            have hbl : blk prev = 1 := if_pos hpl
            rw [hbl, hu0]; change sliceTransfer h (p u.1) * 1 =
              sliceTransfer h (p ⟨0 % e, _⟩) * 1
            exact congrArg (fun x => sliceTransfer h (p x) * 1)
              (Fin.ext (by dsimp only; rw [hu0, Nat.zero_mod]))
          · have hprv_val : prev.1 = u.1.1 - 1 := by
              dsimp [prev]
              rw [show u.1.1 + e - 1 = (u.1.1 - 1) + e by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := u.1.2; omega)]
            have hpnl : prev ≠ last := fun h => by
              have := congrArg Fin.val h; dsimp [last] at this; have := u.1.2; omega
            have hbl : blk prev = pf u.1.1 := by
              dsimp [blk]; rw [if_neg hpnl, hprv_val, show u.1.1 - 1 + 1 = u.1.1 by omega]
            rw [hbl]; change sliceTransfer h (p u.1) * pf u.1.1 =
              sliceTransfer h (p ⟨u.1.1 % e, _⟩) * pf u.1.1
            exact congrArg (fun x => sliceTransfer h (p x) * pf u.1.1)
              (Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt u.1.2).symm))
        rw [hmul_prev]
        by_cases hul : u.1 = last
        · rw [if_pos hul]; dsimp [blk]; rw [if_pos hul]
          rw [show u.1.1 + 1 = e by have := congrArg Fin.val hul; dsimp [last] at this; omega]
        · rw [if_neg hul]; dsimp [blk]; rw [if_neg hul, sub_self]
      · rw [if_neg hwl, Matrix.mul_apply, Finset.sum_eq_single w
          (fun z _ hzw => by simp [E2, hwl, Ne.symm hzw])
          (fun h => absurd (Finset.mem_univ w) h)]
        simp [E2, hwl]
    have hdet_NE2 : (Nmat * E2).det = (1 - pf e).det := by
      let α := {u : Fin e × Fin h // u.1 ≠ last}
      let β := Fin h
      let σ : α ⊕ β ≃ Fin e × Fin h :=
        { toFun := fun z => match z with | Sum.inl a => a.1 | Sum.inr r => (last, r)
          invFun := fun u => if hl : u.1 = last then Sum.inr u.2 else Sum.inl ⟨u, hl⟩
          left_inv := fun z => by
            rcases z with ⟨u, hu⟩ | r; exacts [dif_neg hu, dif_pos rfl]
          right_inv := fun u => by
            by_cases hl : u.1 = last
            · dsimp only; rw [dif_pos hl]; exact Prod.ext hl.symm rfl
            · dsimp only; rw [dif_neg hl] }
      rw [← Matrix.det_submatrix_equiv_self σ (Nmat * E2)]
      let B₁₁ : Matrix α α ℤ := Matrix.of fun a₁ a₂ => Nmat a₁.1 a₂.1
      let B₂₁ : Matrix β α ℤ := Matrix.of fun r a => Nmat (last, r) a.1
      have hblk : (Nmat * E2).submatrix σ σ = Matrix.fromBlocks B₁₁ 0 B₂₁ (1 - pf e) := by
        ext x y; rcases x with ⟨u, hu⟩ | r <;> rcases y with ⟨w, hw⟩ | s
        · simp [σ, hNE2, hw, B₁₁]
        · simp [σ, hNE2, hu]
        · simp [σ, hNE2, hw, B₂₁]
        · simp [σ, hNE2]
      have hB₁₁ : B₁₁.det = 1 := by
        let fα : α → ℕ := fun a => a.1.1.1 * h + a.1.2.1
        have hfα_inj : Function.Injective fα := fun ⟨⟨i₁, l₁⟩, _⟩ ⟨⟨i₂, l₂⟩, _⟩ heq => by
          dsimp [fα] at heq
          have : i₁.1 = i₂.1 ∧ l₁.1 = l₂.1 := by
            have h1 := l₁.2; have h2 := l₂.2
            have hi : i₁.1 = i₂.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (i₁.1 + 1) * h ≤ i₂.1 * h := Nat.mul_le_mul_right h hlt
                nlinarith
              · have : (i₂.1 + 1) * h ≤ i₁.1 * h := Nat.mul_le_mul_right h hgt
                nlinarith
            exact ⟨hi, by rw [hi] at heq; omega⟩
          exact Subtype.ext (Prod.ext (Fin.ext this.1) (Fin.ext this.2))
        -- Order `α` by `fα`: `B₁₁` is lower triangular with `1`s on the diagonal
        have heq_ord : ∃ eqv : Fin (Fintype.card α) ≃ α,
            ∀ s t : Fin (Fintype.card α), s < t → fα (eqv s) < fα (eqv t) := by
          let img : Finset ℕ := Finset.univ.image fα
          have hcard : img.card = Fintype.card α := by
            rw [Finset.card_image_of_injective _ hfα_inj, Finset.card_univ]
          let oiso := img.orderIsoOfFin hcard
          have hmem : ∀ k, (oiso k).1 ∈ img := fun k => (oiso k).2
          choose inv hinv using fun k => Finset.mem_image.mp (hmem k)
          refine ⟨Equiv.ofBijective inv ⟨fun k₁ k₂ hk => oiso.injective (Subtype.ext <| by
              rw [← (hinv k₁).2, ← (hinv k₂).2, hk]),
            fun a => by
              have ha : fα a ∈ img := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
              let k := oiso.symm ⟨fα a, ha⟩
              refine ⟨k, hfα_inj ?_⟩
              rw [(hinv k).2]; exact congrArg Subtype.val (oiso.apply_symm_apply ⟨fα a, ha⟩)⟩,
            fun s t hst => by
              change fα (inv s) < fα (inv t)
              rw [(hinv s).2, (hinv t).2]; exact oiso.strictMono hst⟩
        rcases heq_ord with ⟨eqv, hmono⟩
        rw [← Matrix.det_submatrix_equiv_self eqv B₁₁]
        refine (Matrix.det_of_isLowerTriangular (M := B₁₁.submatrix eqv eqv) ?_).trans
          (Finset.prod_eq_one fun t _ => ?_)
        · intro s t hst
          have hlt := hmono s t hst
          change Nmat (eqv s).1 (eqv t).1 = 0
          have hne : (eqv t).1 ≠ (eqv s).1 := fun h =>
            lt_irrefl _ ((Subtype.ext h ▸ hlt : fα (eqv s) < fα (eqv s)))
          have hnprev : ((eqv t).1.1.1 + 1) % e ≠ (eqv s).1.1.1 := by
            have htl : (eqv t).1.1.1 + 1 < e := by
              have := (eqv t).1.1.2; have hne' := (eqv t).2
              have : (eqv t).1.1.1 ≠ e - 1 := fun h => hne' (Fin.ext h)
              omega
            rw [Nat.mod_eq_of_lt htl]
            have hle_i : (eqv s).1.1.1 ≤ (eqv t).1.1.1 := by
              dsimp [fα] at hlt
              by_contra hgt
              have : ((eqv t).1.1.1 + 1) * h ≤ (eqv s).1.1.1 * h :=
                Nat.mul_le_mul_right h (by omega)
              have := (eqv t).1.2.2; nlinarith
            omega
          simp [Nmat, hne, hnprev]
        · change Nmat (eqv t).1 (eqv t).1 = 1
          have hnprev : ((eqv t).1.1.1 + 1) % e ≠ (eqv t).1.1.1 := by
            have htl : (eqv t).1.1.1 + 1 < e := by
              have := (eqv t).1.1.2; have hne' := (eqv t).2
              have : (eqv t).1.1.1 ≠ e - 1 := fun h => hne' (Fin.ext h)
              omega
            rw [Nat.mod_eq_of_lt htl]; omega
          simp [Nmat, hnprev]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, hB₁₁, one_mul]
    rw [Matrix.det_mul, hE2_det, mul_one] at hdet_NE2
    exact hdet_NE2
  rw [hdet_ext, ← hN_det, ← hLM_det, Matrix.det_mul, hLinv_det, one_mul]

/-- Determinant of `1 - P` is `+1` for every nilpotent integer square matrix `P`. -/
private lemma det_one_sub_of_nilpotent {h m : ℕ} (P : Matrix (Fin h) (Fin h) ℤ)
    (hnil : P ^ m = 0) : (1 - P).det = 1 := by
  let PX : Matrix (Fin h) (Fin h) (Polynomial ℤ) :=
    P.map Polynomial.C * (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin h) (Fin h) (Polynomial ℤ))
  have hpow : ∀ k : ℕ, PX ^ k = (P ^ k).map Polynomial.C *
      ((Polynomial.X : Polynomial ℤ) ^ k) •
        (1 : Matrix (Fin h) (Fin h) (Polynomial ℤ)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ (Polynomial.X : Polynomial ℤ) k, pow_succ P k]
      dsimp only [PX]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul,
        ← Matrix.map_mul]
      rw [mul_comm (Polynomial.X : Polynomial ℤ) (Polynomial.X ^ k)]
  have hgeom : (1 - PX) * (∑ k ∈ Finset.range m, PX ^ k) = 1 := by
    have htel : ∀ d : ℕ, (1 - PX) * (∑ k ∈ Finset.range d, PX ^ k) = 1 - PX ^ d := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
    rw [htel m, hpow m, hnil]; simp
  have hunit : IsUnit (1 - PX).det :=
    isUnit_iff_exists_inv.mpr ⟨(∑ k ∈ Finset.range m, PX ^ k).det, by
      rw [← Matrix.det_mul, hgeom, Matrix.det_one]⟩
  rcases Polynomial.isUnit_iff.mp hunit with ⟨c, _, hc⟩
  let ev : ℤ → Polynomial ℤ →+* ℤ := Polynomial.evalRingHom
  have hev : ∀ x : ℤ, ev x (1 - PX).det = ((1 - PX).map (ev x)).det :=
    fun x => RingHom.map_det (ev x) (1 - PX)
  have h0 : ev 0 (1 - PX).det = 1 := by
    rw [hev 0]
    have hm0 : (1 - PX).map (ev 0) = 1 := by
      ext i j; simp [PX, ev, Matrix.one_apply, apply_ite]
    rw [hm0, Matrix.det_one]
  have h1 : ev 1 (1 - PX).det = (1 - P).det := by
    rw [hev 1]
    have hm1 : (1 - PX).map (ev 1) = 1 - P := by
      ext i j; simp [PX, ev, Matrix.one_apply, apply_ite]
    rw [hm1]
  have heq : ev 1 (1 - PX).det = ev 0 (1 - PX).det := by rw [← hc]; simp [ev]
  rw [← h1, heq, h0]

/-- Finite staircase sequence `stairPts e h he S u` of minimal covered points `(a_0, b_0), ...,
(a_p, b_p)` in `[0, h - l] × [0, l + 1]` rooted at `u = (i, l) ∉ S`. -/
private noncomputable def minCoveredB (e h : ℕ) (he : 0 < e) (S : Finset (Fin e × Fin h))
    (u : Fin e × Fin h) (a : ℕ) : ℕ := by
  classical
  have hex : ∃ b, tubeCovered e h he S u a b := ⟨u.2.1 + 1, Or.inr (Or.inl rfl)⟩
  exact Nat.find hex

private lemma minCoveredB_spec {e h : ℕ} (he : 0 < e) (S : Finset (Fin e × Fin h))
    (u : Fin e × Fin h) (a : ℕ) :
    tubeCovered e h he S u a (minCoveredB e h he S u a) ∧
    minCoveredB e h he S u a ≤ u.2.1 + 1 ∧
    ∀ b < minCoveredB e h he S u a, ¬ tubeCovered e h he S u a b := by
  classical
  have hex : ∃ b, tubeCovered e h he S u a b := ⟨u.2.1 + 1, Or.inr (Or.inl rfl)⟩
  exact ⟨Nat.find_spec hex, Nat.find_min' hex (Or.inr (Or.inl rfl)),
    fun b hb => Nat.find_min hex hb⟩

/-- Exact structural characterization of the minimal covered staircase rooted at `u ∉ S`
(reused for universal PNCR nilpotency here and for minimal left approximations in Sections 6-7). -/
private lemma fin_strictAnti_of_lt_succ {n : ℕ} {f : Fin (n + 1) → ℕ}
    (h : ∀ t : Fin n, f t.succ < f t.castSucc) : StrictAnti f := fun i j hij => by
  have st : ∀ d (c : Fin (n + 1)), i.1 + (d + 1) = c.1 → f c < f i := by
    intro d; induction d with
    | zero =>
      intro c hc; have := h ⟨i.1, by omega⟩
      rwa [show (⟨i.1, _⟩ : Fin n).succ = c from Fin.ext (by dsimp; omega)] at this
    | succ d ih =>
      intro c hc; have := h ⟨i.1 + d + 1, by omega⟩
      rw [show (⟨i.1 + d + 1, _⟩ : Fin n).succ = c from Fin.ext (by dsimp; omega)] at this
      exact lt_trans this (ih ⟨i.1 + d + 1, by omega⟩ (by dsimp; omega))
  exact st (j.1 - i.1 - 1) j (by have : i.1 < j.1 := hij; omega)

lemma stairPts_spec {e h : ℕ} (he : 0 < e) (S : Finset (Fin e × Fin h))
    (u : Fin e × Fin h) (hu : u ∉ S) :
    ∃ (p : ℕ) (af bf : Fin (p + 1) → ℕ),
      af 0 = 0 ∧ bf 0 ≤ u.2.1 + 1 ∧ bf (Fin.last p) = 0 ∧ af (Fin.last p) ≤ h - u.2.1 ∧
      (∀ t : Fin p, af t.castSucc < af t.succ ∧ bf t.succ < bf t.castSucc) ∧
      (∀ t : Fin (p + 1), tubeCovered e h he S u (af t) (bf t)) ∧
      (∀ t : Fin p, ∀ a, af t.castSucc ≤ a → a < af t.succ →
        ∀ b < bf t.castSucc, ¬ tubeCovered e h he S u a b) ∧
      (∀ w, coParetoStep e h he S u w ↔
        ∃ (t : Fin p) (ha1 : 1 ≤ af t.succ) (ha2 : af t.succ ≤ h - u.2.1)
          (hb1 : 1 ≤ bf t.castSucc),
          w = tubeCorner e h he u (af t.succ) (bf t.castSucc) ha1 ha2 hb1) := by
  have hb0_pos : 0 < minCoveredB e h he S u 0 := by
    by_contra h0
    have hz : minCoveredB e h he S u 0 = 0 := by omega
    rcases hz ▸ (minCoveredB_spec he S u 0).1 with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
    · have := u.2.2; omega
    · omega
    · simp only [add_zero, Nat.sub_zero, Nat.mod_eq_of_lt u.1.2, Fin.eta] at hm; exact hu hm
  have hend : minCoveredB e h he S u (h - u.2.1) = 0 := by
    have := (minCoveredB_spec he S u (h - u.2.1)).2.2 0
    by_contra hpos
    exact this (Nat.pos_of_ne_zero hpos) (Or.inl ⟨rfl, rfl⟩)
  have build : ∀ d : ℕ, ∀ curA curB : ℕ, h - u.2.1 - curA ≤ d → curA ≤ h - u.2.1 →
      0 < curB → curB ≤ u.2.1 + 1 → tubeCovered e h he S u curA curB →
      (∀ b < curB, ¬ tubeCovered e h he S u curA b) →
      ∃ (p : ℕ) (af bf : Fin (p + 1) → ℕ),
        af 0 = curA ∧ bf 0 = curB ∧ bf (Fin.last p) = 0 ∧ af (Fin.last p) ≤ h - u.2.1 ∧
        (∀ t : Fin p, af t.castSucc < af t.succ ∧ bf t.succ < bf t.castSucc) ∧
        (∀ t : Fin (p + 1), tubeCovered e h he S u (af t) (bf t)) ∧
        (∀ t : Fin p, ∀ a, af t.castSucc ≤ a → a < af t.succ →
          ∀ b < bf t.castSucc, ¬ tubeCovered e h he S u a b) := by
    intro d; induction d with
    | zero =>
      intro curA curB hd hAle hBp _ _ hmin
      have hA : curA = h - u.2.1 := by omega
      subst hA; exact absurd (Or.inl ⟨rfl, rfl⟩) (hmin 0 hBp)
    | succ d ih =>
      intro curA curB hd hAle hBp hBle hcov hmin
      have hltA : curA < h - u.2.1 := by
        by_contra hge
        have hA : curA = h - u.2.1 := by omega
        subst hA; exact hmin 0 hBp (Or.inl ⟨rfl, rfl⟩)
      have hex : ∃ a, curA < a ∧ a ≤ h - u.2.1 ∧ minCoveredB e h he S u a < curB :=
        ⟨h - u.2.1, hltA, le_rfl, by rwa [hend]⟩
      let a₁ := Nat.find hex
      rcases Nat.find_spec hex with ⟨ha₁_gt, ha₁_le, hb₁_lt⟩
      let b₁ := minCoveredB e h he S u a₁
      have hgap : ∀ a, curA ≤ a → a < a₁ → ∀ b < curB, ¬ tubeCovered e h he S u a b := by
        intro a h1 h2 b hb
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact hmin b hb
        · have hge : curB ≤ minCoveredB e h he S u a := by
            by_contra hlt; exact Nat.find_min hex h2 ⟨hgt, by omega, by omega⟩
          exact (minCoveredB_spec he S u a).2.2 b (lt_of_lt_of_le hb hge)
      by_cases hb₁0 : b₁ = 0
      · refine ⟨1, Fin.cases (motive := fun _ => ℕ) curA (fun _ => a₁),
          Fin.cases (motive := fun _ => ℕ) curB (fun _ => 0),
          rfl, rfl, rfl, ha₁_le,
          fun t => by
            rw [show t = 0 from Fin.ext (by omega)]; exact ⟨ha₁_gt, hBp⟩,
          fun t => Fin.cases hcov (fun _ => hb₁0 ▸ (minCoveredB_spec he S u a₁).1) t,
          fun t => by rw [show t = 0 from Fin.ext (by omega)]; exact hgap⟩
      · rcases ih a₁ b₁ (by omega) ha₁_le (Nat.pos_of_ne_zero hb₁0)
            (le_trans (le_of_lt hb₁_lt) hBle)
            (minCoveredB_spec he S u a₁).1 (minCoveredB_spec he S u a₁).2.2 with
          ⟨q, af', bf', haf'0, hbf'0, hbf'L, haf'L, hmon', hcov', hgap'⟩
        refine ⟨q + 1, Fin.cases curA af', Fin.cases curB bf',
          rfl, rfl, by simpa [Fin.last] using hbf'L, by simpa [Fin.last] using haf'L,
          fun t => Fin.cases (by
            change curA < af' 0 ∧ bf' 0 < curB
            rw [haf'0, hbf'0]; exact ⟨ha₁_gt, hb₁_lt⟩) hmon' t,
          fun t => Fin.cases hcov hcov' t,
          fun t => Fin.cases
            (by change ∀ a, curA ≤ a → a < af' 0 → _; rw [haf'0]; exact hgap) hgap' t⟩
  rcases build (h - u.2.1) 0 (minCoveredB e h he S u 0) (by omega) (Nat.zero_le _) hb0_pos
      (minCoveredB_spec he S u 0).2.1 (minCoveredB_spec he S u 0).1
      (minCoveredB_spec he S u 0).2.2 with
    ⟨p, af, bf, haf0, hbf0, hbfL, hafL, hmon, hcov, hgap⟩
  have haf_mono : StrictMono af := Fin.strictMono_iff_lt_succ.mpr fun t => (hmon t).1
  have hbf_anti : StrictAnti bf := fin_strictAnti_of_lt_succ fun t => (hmon t).2
  have hbf0_le : bf 0 ≤ u.2.1 + 1 := hbf0 ▸ (minCoveredB_spec he S u 0).2.1
  have huncov : ∀ t : Fin p, ∀ a' < af t.succ, ∀ b' < bf t.castSucc,
      ¬ tubeCovered e h he S u a' b' := by
    intro t a' ha' b' hb'
    have hex_s : ∃ s : Fin p, s ≤ t ∧ af s.castSucc ≤ a' ∧ a' < af s.succ := by
      have step : ∀ (k : ℕ) (hk : k < p), a' < af ⟨k + 1, by omega⟩ →
          ∃ s : Fin p, s.1 ≤ k ∧ af s.castSucc ≤ a' ∧ a' < af s.succ := by
        intro k; induction k with
        | zero =>
          intro hk ha1
          exact ⟨⟨0, hk⟩, le_rfl, by change af 0 ≤ a'; rw [haf0]; exact Nat.zero_le _, ha1⟩
        | succ k ih =>
          intro hk ha1
          by_cases hge : af ⟨k + 1, by omega⟩ ≤ a'
          · exact ⟨⟨k + 1, hk⟩, le_rfl, hge, ha1⟩
          · rcases ih (by omega) (by omega) with ⟨s, hs, h1, h2⟩
            exact ⟨s, by omega, h1, h2⟩
      rcases step t.1 t.2 ha' with ⟨s, hs, h1, h2⟩
      exact ⟨s, hs, h1, h2⟩
    rcases hex_s with ⟨s, hst, h1, h2⟩
    have hble : bf t.castSucc ≤ bf s.castSucc :=
      by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact le_rfl
        · exact (hbf_anti (show s.castSucc < t.castSucc from hlt)).le
    exact hgap s a' h1 h2 b' (lt_of_lt_of_le hb' hble)
  refine ⟨p, af, bf, haf0, hbf0_le, hbfL, hafL, hmon, hcov, hgap, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, ha1, ha2, hb1, hb2, hrect, ⟨bR, hbR, hcovR⟩, ⟨aL, haL, hcovL⟩, rfl⟩
    -- Find the unique step `t : Fin p` with `af t.castSucc ≤ aL < af t.succ`.
    have haL_lt : aL < af (Fin.last p) := by
      by_contra hge
      exact hrect (af (Fin.last p)) (by omega) 0 hb1 (hbfL ▸ hcov (Fin.last p))
    have hex_t : ∃ t : Fin p, af t.castSucc ≤ aL ∧ aL < af t.succ := by
      by_contra hno
      have hall : ∀ k : Fin (p + 1), af k ≤ aL := fun k => by
        induction k using Fin.induction with
        | zero => rw [haf0]; exact Nat.zero_le _
        | succ t ih => by_contra hlt; exact hno ⟨t, ih, by omega⟩
      exact absurd (hall (Fin.last p)) (not_le_of_gt haL_lt)
    rcases hex_t with ⟨t, ht1, ht2⟩
    have hb_eq : b = bf t.castSucc := by
      have hge : bf t.castSucc ≤ b := by
        by_contra hlt; exact hgap t aL ht1 ht2 b (by omega) hcovL
      have hle : b ≤ bf t.castSucc := by
        by_contra hgt
        exact hrect (af t.castSucc) (by omega) (bf t.castSucc) (by omega) (hcov t.castSucc)
      omega
    have ha_eq : a = af t.succ := by
      have hge : af t.succ ≤ a := by
        by_contra hlt; exact huncov t a (by omega) bR (hb_eq ▸ hbR) hcovR
      have hle : a ≤ af t.succ := by
        by_contra hgt
        exact hrect (af t.succ) (by omega) (bf t.succ) (hb_eq ▸ (hmon t).2) (hcov t.succ)
      omega
    subst ha_eq hb_eq
    exact ⟨t, ha1, ha2, hb1, rfl⟩
  · rintro ⟨t, ha1, ha2, hb1, rfl⟩
    have hb2 : bf t.castSucc ≤ u.2.1 + 1 := by
      rcases eq_or_lt_of_le (Nat.zero_le t.1) with h0 | hpos
      · have ht0 : t.castSucc = 0 := Fin.ext h0.symm; rwa [ht0]
      · exact ((hbf_anti (show (0 : Fin (p + 1)) < t.castSucc from hpos)).le).trans hbf0_le
    exact ⟨af t.succ, bf t.castSucc, ha1, ha2, hb1, hb2, huncov t,
      ⟨bf t.succ, (hmon t).2, hcov t.succ⟩,
      ⟨af t.castSucc, (hmon t).1, hcov t.castSucc⟩, rfl⟩

/-- Universal transfer-matrix nilpotency for co-Pareto-acyclic complements: summing the unrolled
2D mesh equation over the uncovered staircase of any `u = (k mod e, l) ∉ S` expresses the
backward-evolved state `z k l` as `-∑_t z (k + b_t) (w_t.2)`, which vanishes by strong induction
on the topological rank of `Sᶜ`. -/
private lemma coParetoAcyclic_transfer_nilpotent {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    {S : Finset (Fin e × Fin h)} (hac : CoParetoAcyclic e h he S) :
    ∃ m : ℕ, tubeTransfer e h he S ^ m = 0 := by
  classical
  rcases coParetoAcyclic_rank hac with ⟨rk, hrk_le, hrk_lt⟩
  let m : ℕ := (e * h + 2) * (h + 1) + 2
  let N : ℕ := m * e + (e - 1)
  refine ⟨m, ?_⟩
  let p : ℕ → ℕ → Bool := fun k => compSlice S ⟨k % e, Nat.mod_lt _ he⟩
  have hp_iff : ∀ (k l : ℕ) (hl : l < h),
      p k l = true ↔ ((⟨k % e, Nat.mod_lt _ he⟩ : Fin e), (⟨l, hl⟩ : Fin h)) ∉ S := by
    intro k l hl; simp [p, compSlice, hl]
  have hp_ge : ∀ (k l : ℕ), h ≤ l → p k l = false := fun k l hl => by
    simp [p, compSlice, show ¬ l < h by omega]
  -- Prove `((tubeTransfer ^ m).transpose).mulVec v = 0` for every `v : Fin h → ℤ`.
  suffices hmv : ∀ v : Fin h → ℤ, (tubeTransfer e h he S ^ m).transpose.mulVec v = 0 by
    ext l r
    have h0 := congrFun (hmv (Pi.single l 1)) r
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
  intro v
  -- Backward evolution `x k : Fin h → ℤ` from `k = N` down to `0`.
  let stepBack : ℕ → (Fin h → ℤ) → (Fin h → ℤ) := fun k w =>
    (sliceTransfer h (p k)).transpose.mulVec w
  let xRec : ℕ → (Fin h → ℤ) :=
    Nat.rec (motive := fun _ => Fin h → ℤ) v (fun d cur => stepBack (N - d) cur)
  let x : ℕ → (Fin h → ℤ) := fun k => xRec (N - k)
  have hx_step : ∀ k < N, x k = (sliceTransfer h (p (k + 1))).transpose.mulVec (x (k + 1)) := by
    intro k hk
    have hd : N - k = (N - (k + 1)) + 1 := by omega
    change xRec (N - k) = _; rw [hd]
    change stepBack (N - (N - (k + 1))) (x (k + 1)) = _
    rw [show N - (N - (k + 1)) = k + 1 by omega]
  let zStep : ℕ → ℕ → ℤ → ℤ := fun k d acc =>
    if hl : h - (d + 1) < h then
      if p k (h - (d + 1)) then x k ⟨h - (d + 1), hl⟩ + acc else 0
    else 0
  let zAux : ℕ → ℕ → ℤ := fun k => Nat.rec (motive := fun _ => ℤ) 0 (zStep k)
  let z : ℕ → ℕ → ℤ := fun k l => zAux k (h - l)
  have hz_ge : ∀ k l, h ≤ l → z k l = 0 := fun k l hl => by
    change zAux k (h - l) = 0; rw [Nat.sub_eq_zero_of_le hl]; rfl
  have hz_false : ∀ k l, p k l = false → z k l = 0 := fun k l hpf => by
    by_cases hl : l < h
    · have hd : h - l = (h - (l + 1)) + 1 := by omega
      change zAux k (h - l) = 0; rw [hd]; change zStep k (h - (l + 1)) _ = 0
      dsimp only [zStep]; simp [show h - (h - (l + 1) + 1) = l by omega, hl, hpf]
    · exact hz_ge k l (by omega)
  have hz_true : ∀ k (l : Fin h), p k l.1 = true → z k l.1 = x k l + z k (l.1 + 1) := by
    intro k l hpt
    have hd : h - l.1 = (h - (l.1 + 1)) + 1 := by have := l.2; omega
    change zAux k (h - l.1) = x k l + zAux k (h - (l.1 + 1)); rw [hd]
    change zStep k (h - (l.1 + 1)) (zAux k (h - (l.1 + 1))) = _
    dsimp only [zStep]
    simp [show h - (h - (l.1 + 1) + 1) = l.1 by have := l.2; omega, l.2, hpt]
  -- Exact 1-line unrolled 2D mesh equation on `z`:
  have hmesh_z : ∀ k < N, ∀ l < h, p k l = true →
      (z k l - z k (l + 1)) + (z (k + 1) l - (if 0 < l then z (k + 1) (l - 1) else 0)) = 0 := by
    intro k hk l hl hpt
    let lf : Fin h := ⟨l, hl⟩
    have hdiff : z k l - z k (l + 1) = x k lf := by
      have := hz_true k lf hpt; linarith
    rw [hdiff, hx_step k hk]
    change (∑ r : Fin h, sliceTransfer h (p (k + 1)) r lf * x (k + 1) r) + _ = 0
    simp only [sliceTransfer, Matrix.of_apply, ite_mul, zero_mul, sub_mul,
      show ∀ r : Fin h, (lf.1 + 1 = r.1 + 2 ↔ 0 < l ∧ r.1 = l - 1) from fun r => by
        change l + 1 = r.1 + 2 ↔ _; omega]
    -- Split into the `r = l - 1` term and the `runStart (p (k + 1)) r = l` run sum.
    have hsum1 : (∑ r : Fin h,
        (if p (k + 1) r.1 = true then
          (if 0 < l ∧ r.1 = l - 1 then (1 : ℤ) else 0) * x (k + 1) r else 0)) =
        if 0 < l then (if p (k + 1) (l - 1) = true then x (k + 1) ⟨l - 1, by omega⟩ else 0)
        else 0 := by
      by_cases hlp : 0 < l
      · let r₀ : Fin h := ⟨l - 1, by omega⟩
        rw [if_pos hlp, Finset.sum_eq_single r₀
          (fun r _ hrr => by
            have hne : r.1 ≠ l - 1 := fun he => hrr (Fin.ext he)
            simp [hlp, hne])
          (fun h => absurd (Finset.mem_univ r₀) h)]
        simp [hlp, r₀]
      · simp [hlp]
    have hsum2 : (∑ r : Fin h,
        (if p (k + 1) r.1 = true then
          (if l = runStart (p (k + 1)) r.1 then (1 : ℤ) else 0) * x (k + 1) r else 0)) =
        if 0 < l ∧ p (k + 1) (l - 1) = true then 0 else z (k + 1) l := by
      by_cases hprev : 0 < l ∧ p (k + 1) (l - 1) = true
      · rw [if_pos hprev]; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hpr : p (k + 1) r.1 = true
        · rw [if_pos hpr]
          have hne : l ≠ runStart (p (k + 1)) r.1 := fun he => by
            have hpf := runStart_prev_false (p (k + 1)) (he ▸ hprev.1)
            rw [← he, hprev.2] at hpf; exact Bool.noConfusion hpf
          simp [hne]
        · simp [hpr]
      · rw [if_neg hprev]
        -- Tail induction from `d = 0` (`m = h`) to `d = h - l` (`m = l`):
        have htail : ∀ (m : ℕ), l ≤ m → m ≤ h →
            (∀ q, l ≤ q → q < m → p (k + 1) q = true) →
            (∑ r : Fin h, if m ≤ r.1 ∧ p (k + 1) r.1 = true ∧
              l = runStart (p (k + 1)) r.1 then x (k + 1) r else 0) = z (k + 1) m := by
          intro m hlm hmh
          rcases Nat.exists_eq_add_of_le hmh with ⟨d, hd⟩
          have hm : m = h - d := by omega
          revert m hlm hmh hd; induction d with
          | zero =>
            intro m _ _ _ hm _; rw [hm, Nat.sub_zero, hz_ge (k + 1) h le_rfl]
            exact Finset.sum_eq_zero fun r _ => if_neg (fun hr => absurd hr.1 (not_le_of_gt r.2))
          | succ d ih =>
            intro m hlm hmh hd hm hall
            have hmh' : m < h := by omega
            let mf : Fin h := ⟨m, hmh'⟩
            have hrs_m : runStart (p (k + 1)) m = l := by
              have hstep : ∀ q, l ≤ q → q ≤ m → runStart (p (k + 1)) q = l := by
                intro q hlq hqm; induction q with
                | zero =>
                  have hl0 : l = 0 := by omega
                  rw [hl0]; rfl
                | succ q ihq =>
                  rcases eq_or_lt_of_le hlq with heq | hlt
                  · have hpf : p (k + 1) q = false :=
                      Bool.eq_false_iff.mpr fun ht => hprev ⟨by omega, by rwa [heq]⟩
                    rw [runStart, if_neg (by rw [hpf]; simp), heq]
                  · simp only [runStart, hall q (by omega) (by omega), ↓reduceIte]
                    exact ihq (by omega) (by omega)
              exact hstep m hlm le_rfl
            by_cases hpm : p (k + 1) m = true
            · rw [hz_true (k + 1) mf hpm,
                ← ih (m + 1) (by omega) (by omega) (by omega) (by omega)
                  (fun q h1 h2 => by
                    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with rfl | hlt
                    · exact hpm
                    · exact hall q h1 hlt)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
              congr 1
              · simp [mf, hpm, hrs_m]
              · symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf)]
                have h0 : (if m + 1 ≤ mf.1 ∧ p (k + 1) mf.1 = true ∧
                    l = runStart (p (k + 1)) mf.1 then x (k + 1) mf else 0) = 0 :=
                  if_neg (by simp [mf])
                rw [h0, zero_add]
                refine Finset.sum_congr rfl fun r hr => ?_
                have hne : r.1 ≠ m := fun he => (Finset.mem_erase.mp hr).1 (Fin.ext he)
                by_cases hmr : m ≤ r.1
                · simp only [hmr, show m + 1 ≤ r.1 by omega, true_and]
                · simp only [hmr, show ¬ m + 1 ≤ r.1 by omega, false_and, ↓reduceIte]
            · have hpmf : p (k + 1) m = false := Bool.eq_false_iff.mpr hpm
              rw [hz_false (k + 1) m hpmf]
              refine Finset.sum_eq_zero fun r _ => if_neg ?_
              rintro ⟨hmr, hpr, hrs⟩
              rcases eq_or_lt_of_le hmr with heq | hlt
              · exact hpm (heq ▸ hpr)
              · have := runStart_mem (p (k + 1)) (show runStart (p (k + 1)) r.1 ≤ m by omega) hlt
                exact hpm this
        refine (Finset.sum_congr rfl fun r _ => ?_).trans
          (htail l le_rfl (le_of_lt hl) fun _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl l))
        by_cases hpr : p (k + 1) r.1 = true
        · by_cases hrs : l = runStart (p (k + 1)) r.1
          · simp [hpr, hrs, runStart_le (p (k + 1)) r.1]
          · simp [hpr, hrs]
        · simp [hpr]
    have hsplit : (∑ r : Fin h,
        (if p (k + 1) r.1 = true then
          (if 0 < l ∧ r.1 = l - 1 then (1 : ℤ) else 0) * x (k + 1) r -
          (if l = runStart (p (k + 1)) r.1 then 1 else 0) * x (k + 1) r else 0)) =
        (∑ r : Fin h, if p (k + 1) r.1 = true then
          (if 0 < l ∧ r.1 = l - 1 then (1 : ℤ) else 0) * x (k + 1) r else 0) -
        (∑ r : Fin h, if p (k + 1) r.1 = true then
          (if l = runStart (p (k + 1)) r.1 then (1 : ℤ) else 0) * x (k + 1) r else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by by_cases hp' : p (k + 1) r.1 = true <;> simp [hp']
    rw [show (∑ r : Fin h, if p (k + 1) r.1 = true then
          (if 0 < l ∧ r.1 = l - 1 then 1 * x (k + 1) r else 0) -
          (if l = runStart (p (k + 1)) r.1 then 1 * x (k + 1) r else 0) else 0) =
        (∑ r : Fin h, if p (k + 1) r.1 = true then
          (if 0 < l ∧ r.1 = l - 1 then (1 : ℤ) else 0) * x (k + 1) r -
          (if l = runStart (p (k + 1)) r.1 then 1 else 0) * x (k + 1) r else 0) from
      Finset.sum_congr rfl fun r _ => by simp only [ite_mul, zero_mul],
      hsplit, hsum1, hsum2]
    by_cases hlp : 0 < l
    · by_cases hpr : p (k + 1) (l - 1) = true
      · have hzt := hz_true (k + 1) ⟨l - 1, by omega⟩ hpr
        simp only [hlp, hpr, and_self, ↓reduceIte]
        have hl1 : l - 1 + 1 = l := by omega
        rw [hl1] at hzt; dsimp at hzt; linarith
      · have hpf : p (k + 1) (l - 1) = false := Bool.eq_false_iff.mpr hpr
        simp only [hlp, hpr, Bool.false_eq_true, and_false, ↓reduceIte]
        rw [hz_false (k + 1) (l - 1) hpf]; abel
    · simp only [hlp, false_and, ↓reduceIte]; abel
  -- Staircase telescoping identity: for `k + h + 1 ≤ N` and `u = (k % e, l) ∉ S`,
  -- `z k l + ∑_{t : Fin q} z (k + bf t.castSucc) (corner_t).2.1 = 0`.
  have hstair_z : ∀ (k : ℕ), k + (h + 1) ≤ N → ∀ (l : Fin h),
      let u : Fin e × Fin h := (⟨k % e, Nat.mod_lt _ he⟩, l)
      ∀ (hu : u ∉ S),
        ∃ (q : ℕ) (bs : Fin q → ℕ) (ws : Fin q → Fin e × Fin h),
          (∀ t, 1 ≤ bs t ∧ bs t ≤ h + 1 ∧ (k + bs t) % e = (ws t).1.1 ∧
            coParetoStep e h he S u (ws t)) ∧
          z k l.1 + ∑ t : Fin q, z (k + bs t) (ws t).2.1 = 0 := by
    intro k hkN l u hu
    rcases stairPts_spec he S u hu with
      ⟨q, af, bf, haf0, hbf0, hbfL, hafL, hmon, hcov, hgap, hcp⟩
    have haf_le : ∀ s : Fin (q + 1), af s ≤ h - l.1 := fun s => by
      rcases eq_or_lt_of_le (Fin.le_last s) with rfl | hlt
      · exact hafL
      · exact ((Fin.strictMono_iff_lt_succ.mpr fun t => (hmon t).1) hlt).le.trans hafL
    have hbf_le : ∀ s : Fin (q + 1), bf s ≤ l.1 + 1 := fun s => by
      rcases eq_or_lt_of_le (Nat.zero_le s.1) with h0 | hpos
      · rwa [show s = 0 from Fin.ext h0.symm]
      · exact ((fin_strictAnti_of_lt_succ fun t => (hmon t).2)
          (show (0 : Fin (q + 1)) < s from hpos)).le.trans hbf0
    have ha1 : ∀ t : Fin q, 1 ≤ af t.succ := fun t => by
      have := (hmon t).1; omega
    have ha2 : ∀ t : Fin q, af t.succ ≤ h - l.1 := fun t => haf_le t.succ
    have hb1 : ∀ t : Fin q, 1 ≤ bf t.castSucc := fun t => by
      have := (hmon t).2; omega
    let ws : Fin q → Fin e × Fin h := fun t =>
      tubeCorner e h he u (af t.succ) (bf t.castSucc) (ha1 t) (ha2 t) (hb1 t)
    -- Grid function `g a b := if b ≤ l.1 + a then z (k + b) (l.1 + a - b) else 0`
    let g : ℕ → ℕ → ℤ := fun a b => if b ≤ l.1 + a then z (k + b) (l.1 + a - b) else 0
    have hcell : ∀ a < h - l.1, ∀ b ≤ l.1, ¬ tubeCovered e h he S u a b →
        (g a b - g (a + 1) b) + (g (a + 1) (b + 1) - g a (b + 1)) = 0 := by
      intro a ha b hb hnc
      have hns : ((⟨(k + b) % e, Nat.mod_lt _ he⟩ : Fin e),
          (⟨l.1 + a - b, by have := l.2; omega⟩ : Fin h)) ∉ S := fun hm => by
        refine hnc (Or.inr (Or.inr ⟨by dsimp only [u]; have := l.2; omega,
          by dsimp only [u]; omega, ?_⟩))
        have hmod : (k % e + b) % e = (k + b) % e := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [u, hmod] using hm
      have hpt : p (k + b) (l.1 + a - b) = true := (hp_iff _ _ (by have := l.2; omega)).mpr hns
      have hm := hmesh_z (k + b) (by have := l.2; omega) (l.1 + a - b)
        (by have := l.2; omega) hpt
      have h1 : g a b = z (k + b) (l.1 + a - b) := if_pos (by omega)
      have h2 : g (a + 1) b = z (k + b) (l.1 + a - b + 1) := by
        simp only [g, if_pos (show b ≤ l.1 + (a + 1) by omega)]
        congr 1; omega
      have h3 : g (a + 1) (b + 1) = z (k + b + 1) (l.1 + a - b) := by
        simp only [g, if_pos (show b + 1 ≤ l.1 + (a + 1) by omega)]
        congr 1; omega
      have h4 : g a (b + 1) =
          if 0 < l.1 + a - b then z (k + b + 1) (l.1 + a - b - 1) else 0 := by
        by_cases hpos : 0 < l.1 + a - b
        · rw [if_pos hpos]; simp only [g, if_pos (show b + 1 ≤ l.1 + a by omega)]
          congr 1
        · rw [if_neg hpos]; simp only [g, if_neg (show ¬ b + 1 ≤ l.1 + a by omega)]
      rw [h1, h2, h3, h4]; exact hm
    have hrect_sum : ∀ (a₀ a₁ b₀ : ℕ), a₀ ≤ a₁ → a₁ ≤ h - l.1 → b₀ ≤ l.1 + 1 →
        (∀ a, a₀ ≤ a → a < a₁ → ∀ b < b₀, ¬ tubeCovered e h he S u a b) →
        g a₀ 0 - g a₁ 0 + g a₁ b₀ - g a₀ b₀ = 0 := by
      intro a₀ a₁ b₀ ha01 ha1h hb0l hnc
      have hcol : ∀ a, a₀ ≤ a → a < a₁ →
          (g a 0 - g (a + 1) 0) + (g (a + 1) b₀ - g a b₀) = 0 := fun a h1 h2 => by
        have hstep : ∀ c ≤ b₀, (g a 0 - g (a + 1) 0) + (g (a + 1) c - g a c) = 0 := by
          intro c; induction c with
          | zero => intro _; abel
          | succ c ih =>
            intro hc
            have hprev := ih (by omega)
            have hcl := hcell a (by omega) c (by omega) (hnc a h1 h2 c hc)
            linarith
        exact hstep b₀ le_rfl
      have hrow : ∀ d, a₀ + d ≤ a₁ →
          g a₀ 0 - g (a₀ + d) 0 + g (a₀ + d) b₀ - g a₀ b₀ = 0 := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hcol (a₀ + d) (by omega) (by omega)
          rw [show a₀ + (d + 1) = a₀ + d + 1 by omega]; linarith
      simpa [show a₀ + (a₁ - a₀) = a₁ by omega] using hrow (a₁ - a₀) (by omega)
    have hcov0 : ∀ t : Fin (q + 1), g (af t) (bf t) = 0 := fun t => by
      rcases hcov t with ⟨ha, hb⟩ | hb | ⟨halt, hbl, hmem⟩
      · dsimp [u] at ha; rw [ha, hb]
        change (if 0 ≤ l.1 + (h - l.1) then z (k + 0) (l.1 + (h - l.1) - 0) else 0) = 0
        rw [if_pos (Nat.zero_le _), add_zero, Nat.sub_zero,
          show l.1 + (h - l.1) = h by have := l.2; omega]
        exact hz_ge k h le_rfl
      · have ht0 : t = 0 := by
          by_contra hne
          have hpos : (0 : Fin (q + 1)) < t := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
          have := (fin_strictAnti_of_lt_succ fun s => (hmon s).2) hpos
          dsimp [u] at hbf0 hb; omega
        dsimp [u] at hb; rw [ht0] at hb ⊢; rw [haf0, hb]; simp [g]
      · dsimp [u] at halt hbl hmem
        rw [show g (af t) (bf t) = z (k + bf t) (l.1 + af t - bf t) from if_pos (by omega)]
        refine hz_false _ _ (Bool.eq_false_iff.mpr fun hpt => ?_)
        have hns := (hp_iff (k + bf t) (l.1 + af t - bf t) (by omega)).mp hpt
        have hmod : (k + bf t) % e = (k % e + bf t) % e := (Nat.mod_add_mod k e (bf t)).symm
        simp only [hmod] at hns; exact hns hmem
    have hslice : ∀ t : Fin q,
        g (af t.castSucc) 0 - g (af t.succ) 0 + z (k + bf t.castSucc) (ws t).2.1 = 0 :=
      fun t => by
      have hr := hrect_sum (af t.castSucc) (af t.succ) (bf t.castSucc)
        (le_of_lt (hmon t).1) (ha2 t) (hbf_le t.castSucc) (hgap t)
      rw [hcov0 t.castSucc, sub_zero] at hr
      have hgw : g (af t.succ) (bf t.castSucc) = z (k + bf t.castSucc) (ws t).2.1 := by
        have h1 := ha1 t; have h2 := hbf_le t.castSucc
        dsimp only [g, ws, tubeCorner, u]
        by_cases htop : bf t.castSucc = l.1 + 1
        · rw [dif_pos htop, if_pos (by omega)]; dsimp only; congr 1; omega
        · rw [dif_neg htop, if_pos (by omega)]
      rwa [hgw] at hr
    have htot := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin q))) fun t _ => hslice t
    rw [Finset.sum_add_distrib] at htot
    have htel_af : (∑ t : Fin q, (g (af t.castSucc) 0 - g (af t.succ) 0)) =
        g (af 0) 0 - g (af (Fin.last q)) 0 := by
      have aux : ∀ (d : ℕ) (fn : Fin (d + 1) → ℤ),
          (∑ t : Fin d, (fn t.castSucc - fn t.succ)) = fn 0 - fn (Fin.last d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro fn; rw [Fin.sum_univ_castSucc]
          have hih := ih (fn ∘ Fin.castSucc); dsimp only [Function.comp_apply] at hih
          have hcs : ∀ t : Fin d, (t.castSucc).succ = t.succ.castSucc := fun _ => rfl
          simp_rw [← hcs] at hih; rw [hih]; dsimp; abel
      exact aux q (fun s => g (af s) 0)
    rw [htel_af, show g (af (Fin.last q)) 0 = 0 by rw [← hbfL]; exact hcov0 (Fin.last q),
      sub_zero, haf0] at htot
    have hg00 : g 0 0 = z k l.1 := by simp [g]
    rw [hg00] at htot
    refine ⟨q, fun t => bf t.castSucc, ws, fun t => ⟨hb1 t, ?_, ?_, ?_⟩, htot⟩
    · exact Nat.le_trans (hbf_le t.castSucc) (Nat.succ_le_succ (le_of_lt l.2))
    · dsimp only [ws, tubeCorner, u]
      have hmod : ∀ c, (k % e + c) % e = (k + c) % e := fun c => Nat.mod_add_mod k e c
      by_cases htop : bf t.castSucc = l.1 + 1
      · rw [dif_pos htop]; dsimp only; rw [htop, add_assoc, hmod]
      · rw [dif_neg htop]; dsimp only; rw [hmod]
    · exact (hcp (ws t)).mpr ⟨t, ha1 t, ha2 t, hb1 t, rfl⟩
  -- 2-line induction on topological rank `d ≥ rk u`: `z k l = 0` for all `k + (d + 1)*(h + 1) ≤ N`.
  have hz_vanish : ∀ (d : ℕ) (k : ℕ), k + (d + 1) * (h + 1) ≤ N → ∀ l : Fin h,
      ((⟨k % e, Nat.mod_lt _ he⟩ : Fin e), l) ∉ S →
      rk (⟨k % e, Nat.mod_lt _ he⟩, l) ≤ d → z k l.1 = 0 := by
    intro d; induction d with
    | zero =>
      intro k hkN l hu hrk
      rcases hstair_z k (by omega) l hu with ⟨q, bs, ws, hws, hsum⟩
      have h0 : ∑ t : Fin q, z (k + bs t) (ws t).2.1 = 0 := Finset.sum_eq_zero fun t _ => by
        rcases hws t with ⟨_, _, hmod, hcp⟩
        by_cases hmem : ws t ∈ S
        · refine hz_false _ _ (Bool.eq_false_iff.mpr fun hpt => ?_)
          have hns := (hp_iff (k + bs t) (ws t).2.1 (ws t).2.2).mp hpt
          have hwe : ((⟨(k + bs t) % e, Nat.mod_lt _ he⟩ : Fin e),
              (⟨(ws t).2.1, (ws t).2.2⟩ : Fin h)) = ws t := Prod.ext (Fin.ext hmod) rfl
          exact hns (hwe.symm ▸ hmem)
        · exact absurd (hrk_lt _ _ ⟨hu, hmem, hcp⟩) (by omega)
      linarith
    | succ d ih =>
      intro k hkN l hu hrk
      rcases hstair_z k (by nlinarith) l hu with ⟨q, bs, ws, hws, hsum⟩
      have h0 : ∑ t : Fin q, z (k + bs t) (ws t).2.1 = 0 := Finset.sum_eq_zero fun t _ => by
        rcases hws t with ⟨_, hbs, hmod, hcp⟩
        by_cases hmem : ws t ∈ S
        · refine hz_false _ _ (Bool.eq_false_iff.mpr fun hpt => ?_)
          have hns := (hp_iff (k + bs t) (ws t).2.1 (ws t).2.2).mp hpt
          have hwe : ((⟨(k + bs t) % e, Nat.mod_lt _ he⟩ : Fin e),
              (⟨(ws t).2.1, (ws t).2.2⟩ : Fin h)) = ws t := Prod.ext (Fin.ext hmod) rfl
          exact hns (hwe.symm ▸ hmem)
        · have hlt := hrk_lt _ _ ⟨hu, hmem, hcp⟩
          have hw_eq : ((⟨(k + bs t) % e, Nat.mod_lt _ he⟩ : Fin e), (ws t).2) = ws t :=
            Prod.ext (Fin.ext hmod) rfl
          exact ih (k + bs t) (by nlinarith) (ws t).2 (hw_eq.symm ▸ hmem)
            (by rw [hw_eq]; omega)
      linarith
  have hze : ∀ l : ℕ, z e l = 0 := fun l => by
    by_cases hl : l < h
    · by_cases hm : ((⟨e % e, Nat.mod_lt _ he⟩ : Fin e), (⟨l, hl⟩ : Fin h)) ∈ S
      · exact hz_false e l (Bool.eq_false_iff.mpr fun hpt => ((hp_iff e l hl).mp hpt) hm)
      · have hbd : e + (e * h + 1) * (h + 1) ≤ N := by
          have hm_ge : (e * h + 1) * (h + 1) + 1 ≤ m := by
            have hm_eq : (e * h + 1) * (h + 1) + (h + 1) = (e * h + 2) * (h + 1) := by ring1
            change _ ≤ (e * h + 2) * (h + 1) + 2; omega
          have hN : N = m * e + (e - 1) := rfl
          have h1 : (m - 1) * 1 ≤ (m - 1) * e := Nat.mul_le_mul_left (m - 1) he
          have h2 : m * e = (m - 1) * e + e := by
            rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
          omega
        exact hz_vanish (e * h) e hbd ⟨l, hl⟩ hm (hrk_le _)
    · exact hz_ge e l (by omega)
  have hxe1 : x (e - 1) = 0 := by
    rw [hx_step (e - 1) (by
      have : 1 * e ≤ m * e := Nat.mul_le_mul_right e (by dsimp [m]; omega)
      dsimp [N]; omega), show e - 1 + 1 = e by omega]
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sliceTransfer,
      Matrix.of_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hpl : p e l.1 = true
    · have hxl : x e l = 0 := by
        have := hz_true e l hpl; rw [hze l.1, hze (l.1 + 1)] at this; linarith
      rw [hxl, mul_zero]
    · simp [hpl]
  have hper : ∀ (q d : ℕ), q < m → d ≤ e →
      x (q * e + (e - 1)) =
        (transferPrefix h p d).transpose.mulVec (x (q * e + (e - 1) + d)) := by
    intro q d hqm; induction d with
    | zero => intro _; simp [transferPrefix]
    | succ d ih =>
      intro hde
      have hlt : q * e + (e - 1) + d < N := by
        have h1 : (q + 1) * e ≤ m * e := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hqm)
        rw [Nat.add_mul, one_mul] at h1
        have hN : N = m * e + (e - 1) := rfl
        omega
      rw [ih (by omega), hx_step _ hlt, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        show q * e + (e - 1) + d + 1 = q * e + (e - 1) + (d + 1) by omega]
      congr 2
      have hpeq : p (q * e + (e - 1) + (d + 1)) = p d := by
        funext l; dsimp only [p]; congr 2
        have hqe : (q + 1) * e = q * e + e := by rw [Nat.add_mul, one_mul]
        rw [show q * e + (e - 1) + (d + 1) = d + (q + 1) * e by omega,
          Nat.add_mul_mod_self_right]
      rw [hpeq]; rfl
  have hpow_x : ∀ q ≤ m,
      x (e - 1) = (tubeTransfer e h he S ^ q).transpose.mulVec (x (q * e + (e - 1))) := by
    intro q; induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hqm
      rw [ih (by omega), hper q e (by omega) le_rfl, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul,
        show q * e + (e - 1) + e = (q + 1) * e + (e - 1) by
          rw [Nat.add_one_mul]; omega, pow_succ']
      rfl
  have hfin := hpow_x m le_rfl
  have hxN : x N = v := by change xRec (N - N) = v; rw [Nat.sub_self]; rfl
  change (tubeTransfer e h he S ^ m).transpose.mulVec v = 0
  rw [← hxN, ← hfin, hxe1]

/-- Universal unimodular positivity (`det = +1`) for every co-Pareto-acyclic complement `Sᶜ`. -/
lemma coParetoAcyclic_det_eq_one {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    {S : Finset (Fin e × Fin h)} (hac : CoParetoAcyclic e h he S) :
    (1 - tubeTransfer e h he S).det = 1 := by
  rcases coParetoAcyclic_transfer_nilpotent he hh hac with ⟨m, hm⟩
  exact det_one_sub_of_nilpotent _ hm

/-- In every `SplitStableTube`, every finite-dimensional NCR is unconditionally a PNCR. -/
private lemma SplitStableTube.ncr_imp_pncr {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {e h : ℕ} (T : SplitStableTube K A e h)
    (M : Type u) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [FiniteDimensional K M] (hncr : IsNCR A M) :
    IsPNCR K A M := by
  let _ := hncr.1
  rcases T.faithful_support M with ⟨S, N, idx, hsupp, ⟨eM⟩⟩
  have hac : CoParetoAcyclic e h T.he S := (T.hasFiniteGlobalDim_iff S idx hsupp eM).mp hncr.2
  have hcd := T.hasCartanDet_of_decomp S idx hsupp eM
  rw [stableMesh_minor_eq_transfer_det T.he S, coParetoAcyclic_det_eq_one T.he T.hh hac] at hcd
  exact ⟨hncr.1, hcd⟩

/-- Combinatorial greatness criterion for any `SplitStableTube K A e h`. -/
private lemma SplitStableTube.isGreatAlgebra_iff {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {e h : ℕ} (T : SplitStableTube K A e h) :
    IsGreatAlgebra K A ↔
      ∀ S : Finset (Fin e × Fin h),
        (1 - tubeTransfer e h T.he S).det = 1 → CoParetoAcyclic e h T.he S := by
  let _ := T.instAG; let _ := T.instModK; let _ := T.instModA
  let _ := T.instTower; let _ := T.instFD
  constructor
  · intro hgr S hdet
    rcases T.clusterMod_spec S with ⟨hfd, hfaith, hcd, hncr⟩
    let _ := hfd
    rw [stableMesh_minor_eq_transfer_det T.he S, hdet] at hcd
    exact hncr.mp ((hgr (T.clusterMod S)).mpr ⟨hfaith, hcd⟩)
  · intro hcomb M _ _ _ _ _
    refine ⟨T.ncr_imp_pncr M, fun ⟨hfaith, hcd⟩ => ?_⟩
    let _ := hfaith
    rcases T.faithful_support M with ⟨S, N, idx, hsupp, ⟨eM⟩⟩
    have hcd' := T.hasCartanDet_of_decomp S idx hsupp eM
    rw [stableMesh_minor_eq_transfer_det T.he S] at hcd'
    exact ⟨hfaith,
      (T.hasFiniteGlobalDim_iff S idx hsupp eM).mpr (hcomb S (hasCartanDet_unique hcd' hcd))⟩

/-- Combinatorial unimodular greatness criterion for any `SplitStableTube K A e h`. -/
private lemma SplitStableTube.isUnimodularGreatAlgebra_iff {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (T : SplitStableTube K A e h) :
    IsUnimodularGreatAlgebra K A ↔
      (∀ S : Finset (Fin e × Fin h),
        (1 - tubeTransfer e h T.he S).det = 1 → CoParetoAcyclic e h T.he S) ∧
      (∀ S : Finset (Fin e × Fin h), (1 - tubeTransfer e h T.he S).det ≠ -1) := by
  let _ := T.instAG; let _ := T.instModK; let _ := T.instModA
  let _ := T.instTower; let _ := T.instFD
  constructor
  · intro hugr
    refine ⟨fun S hdet => ?_, fun S hm1 => ?_⟩
    · rcases T.clusterMod_spec S with ⟨hfd, hfaith, hcd, hncr⟩
      let _ := hfd
      rw [stableMesh_minor_eq_transfer_det T.he S, hdet] at hcd
      exact hncr.mp ((hugr (T.clusterMod S)).mpr ⟨hfaith, Or.inl hcd⟩)
    · rcases T.clusterMod_spec S with ⟨hfd, hfaith, hcd, hncr⟩
      let _ := hfd
      rw [stableMesh_minor_eq_transfer_det T.he S] at hcd
      have hac := hncr.mp ((hugr (T.clusterMod S)).mpr ⟨hfaith, Or.inr (hm1 ▸ hcd)⟩)
      have h1 := coParetoAcyclic_det_eq_one T.he T.hh hac; omega
  · rintro ⟨hgr, hno⟩ M _ _ _ _ _
    refine ⟨fun hncr => ?_, fun ⟨hfaith, hd⟩ => ?_⟩
    · rcases T.ncr_imp_pncr M hncr with ⟨hf, hcd⟩; exact ⟨hf, Or.inl hcd⟩
    · let _ := hfaith
      rcases T.faithful_support M with ⟨S, N, idx, hsupp, ⟨eM⟩⟩
      have hcd' := T.hasCartanDet_of_decomp S idx hsupp eM
      rw [stableMesh_minor_eq_transfer_det T.he S] at hcd'
      rcases hd with hcd | hcd
      · exact ⟨hfaith,
          (T.hasFiniteGlobalDim_iff S idx hsupp eM).mpr (hgr S (hasCartanDet_unique hcd' hcd))⟩
      · exact absurd (hasCartanDet_unique hcd' hcd) (hno S)

/-- Determinant of the `k × k` single-run block `I_k + E_{·, 0} - E_{·, ·+1}` equals `k + 1`. -/
lemma singleRun_det : ∀ d : ℕ,
    (Matrix.of fun i j : Fin (d + 1) =>
      (if j = i then (1 : ℤ) else 0) + (if j.1 = 0 then 1 else 0) -
      (if j.1 = i.1 + 1 then 1 else 0)).det = (d : ℤ) + 2
  | 0 => by rw [Matrix.det_fin_one]; simp
  | d + 1 => by
      let A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ := Matrix.of fun i j =>
        (if j = i then 1 else 0) + (if j.1 = 0 then 1 else 0) - (if j.1 = i.1 + 1 then 1 else 0)
      change A.det = (d : ℤ) + 1 + 2
      have hne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := Fin.ne_of_val_ne (by simp)
      rw [Matrix.det_succ_row A (Fin.last (d + 1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (d + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ 0⟩),
        Finset.sum_eq_zero (fun j hj => by
          have hj0 := (Finset.mem_erase.mp hj).1
          have hjl := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hA0 : A (Fin.last (d + 1)) j = 0 := by
            have hj0' : j.1 ≠ 0 := Fin.val_ne_of_ne hj0
            have hjl' : j.1 ≠ d + 1 := Fin.val_ne_of_ne hjl
            simp only [A, Matrix.of_apply, hjl, ↓reduceIte, hj0', Fin.val_last]; omega
          rw [hA0, mul_zero, zero_mul]), add_zero]
      have hsub1 : A.submatrix (Fin.last (d + 1)).succAbove (Fin.last (d + 1)).succAbove =
          Matrix.of fun i j : Fin (d + 1) =>
            (if j = i then 1 else 0) + (if j.1 = 0 then 1 else 0) -
            (if j.1 = i.1 + 1 then 1 else 0) := by
        ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, Matrix.of_apply,
          Fin.castSucc_inj, Fin.val_castSucc]
      have hsub0 : (A.submatrix (Fin.last (d + 1)).succAbove (0 : Fin (d + 2)).succAbove).det =
          (-1 : ℤ) ^ (d + 1) := by
        refine (Matrix.det_of_isLowerTriangular _ fun i j hij => ?_).trans ?_
        · have hlt : i.1 < j.1 := hij
          have hne_ji : j.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp; omega)
          have hne_s0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          have hne_s1 : j.1 + 1 ≠ i.1 + 1 := by omega
          simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, A,
            Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, hne_ji, hne_s0, hne_s1, ↓reduceIte]
          norm_num
        · simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, A,
            Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, ↓reduceIte,
            show ∀ i : Fin (d + 1), i.succ ≠ i.castSucc from fun i => Fin.ne_of_val_ne (by simp),
            Nat.succ_ne_zero, zero_add, zero_sub, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      have hp1 : (-1 : ℤ) ^ ((Fin.last (d + 1)).1 + (Fin.last (d + 1)).1) = 1 := by
        rw [← Nat.two_mul, pow_mul]; norm_num
      have hp0 : (-1 : ℤ) ^ ((Fin.last (d + 1)).1 + (0 : Fin (d + 2)).1) * (-1) ^ (d + 1) = 1 := by
        simp only [Fin.val_last, Fin.val_zero, add_zero, ← pow_add, ← Nat.two_mul, pow_mul]
        norm_num
      have ha1 : A (Fin.last (d + 1)) (Fin.last (d + 1)) = 1 := by simp [A]
      have ha0 : A (Fin.last (d + 1)) 0 = 1 := by simp [A, hne]
      rw [hsub1, singleRun_det d, hsub0, hp1, ha1, ha0, one_mul, one_mul, mul_one, hp0]; omega

/-- Rank `e = 1`: `1 ≤ det(1 - sliceTransfer h p)` for all `p`, with equality iff `∀ l < h, ¬ p l`.
Hence every rank-`1` tube is unimodularly great with unique basic NCR `S = univ`. -/
private lemma sliceTransfer_one_sub_det_ge_one : ∀ (h : ℕ) (p : ℕ → Bool),
    1 ≤ (1 - sliceTransfer h p).det ∧
      ((1 - sliceTransfer h p).det = 1 ↔ ∀ l : Fin h, p l.1 = false)
  | 0, _ => by simp [IsEmpty.forall_iff]
  | h + 1, p => by
      by_cases htop : p h = false
      · have hred : (1 - sliceTransfer (h + 1) p).det = (1 - sliceTransfer h p).det := by
          rw [Matrix.det_succ_row _ (Fin.last h), Finset.sum_eq_single (Fin.last h)
            (fun j _ hj => by simp [sliceTransfer, htop, hj.symm])
            (fun hn => absurd (Finset.mem_univ _) hn)]
          have hpow : (-1 : ℤ) ^ (h + h) = 1 := by rw [← Nat.two_mul, pow_mul]; norm_num
          have hsub : (1 - sliceTransfer (h + 1) p).submatrix
              (Fin.last h).succAbove (Fin.last h).succAbove = 1 - sliceTransfer h p := by
            ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.sub_apply,
              Matrix.one_apply, sliceTransfer, Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]
          rw [hsub]; simp only [Fin.val_last, hpow, one_mul, Matrix.sub_apply, Matrix.one_apply,
            ↓reduceIte, sliceTransfer, Matrix.of_apply, htop, Bool.false_eq_true, sub_zero]
        rw [hred]
        rcases sliceTransfer_one_sub_det_ge_one h p with ⟨hle, hiff⟩
        exact ⟨hle, hiff.trans ⟨fun hf l => Fin.lastCases htop (fun i => hf i) l,
          fun hf i => hf i.castSucc⟩⟩
      · have hpt : p h = true := Bool.eq_true_of_not_eq_false htop
        let s := runStart p h
        have hsh : s ≤ h := runStart_le p h
        let d := h - s
        let eqv : Fin s ⊕ Fin (d + 1) ≃ Fin (h + 1) := finSumFinEquiv.trans (finCongr (by omega))
        have hblk : (1 - sliceTransfer (h + 1) p).submatrix eqv eqv = Matrix.fromBlocks
            (1 - sliceTransfer s p)
            (Matrix.of fun i j => (1 - sliceTransfer (h + 1) p) (eqv (Sum.inl i)) (eqv (Sum.inr j)))
            0
            (Matrix.of fun i j : Fin (d + 1) =>
              (if j = i then 1 else 0) + (if j.1 = 0 then 1 else 0) -
              (if j.1 = i.1 + 1 then 1 else 0)) := by
          have hall : ∀ k, s ≤ k → k ≤ h → p k = true ∧ runStart p k = s := fun k h1 h2 => by
            have hp1 : p k = true := by
              rcases eq_or_lt_of_le h2 with rfl | hlt
              · exact hpt
              · exact runStart_mem p h1 hlt
            refine ⟨hp1, ?_⟩
            induction k with
            | zero => change 0 = s; omega
            | succ k ih =>
              rcases eq_or_lt_of_le h1 with heq | hlt
              · have hspos : 0 < s := by omega
                have hpf : p k = false := by
                  have hsk : runStart p h - 1 = k := by change s - 1 = k; omega
                  rw [← hsk]; exact runStart_prev_false p hspos
                simp [runStart, hpf, heq]
              · have hk := ih (by omega) (by omega)
                have hpk : p k = true := runStart_mem p (show runStart p h ≤ k by omega) (by omega)
                simp [runStart, hpk, hk]
          ext x y; rcases x with i | i <;> rcases y with j | j
          · have heq_ij : (eqv (Sum.inl i) = eqv (Sum.inl j)) ↔ i = j := by
              rw [eqv.injective.eq_iff, Sum.inl.injEq]
            simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, heq_ij,
              sliceTransfer, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
            simp only [eqv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
              Fin.val_cast, Fin.val_castAdd]
          · rfl
          · rcases hall (s + i.1) (by omega) (by omega) with ⟨hpi, hrsi⟩
            have hne_ij : eqv (Sum.inr i) ≠ eqv (Sum.inl j) := eqv.injective.ne Sum.inr_ne_inl
            simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, hne_ij,
              ↓reduceIte, sliceTransfer, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply]
            simp only [eqv, Equiv.trans_apply, finSumFinEquiv_apply_left,
              finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
              Fin.val_natAdd, hpi, ↓reduceIte, hrsi, show j.1 + 1 ≠ s + i.1 + 2 by omega,
              show j.1 ≠ s by omega, sub_zero]
          · rcases hall (s + i.1) (by omega) (by omega) with ⟨hpi, hrsi⟩
            have heq_ij : (eqv (Sum.inr i) = eqv (Sum.inr j)) ↔ j = i := by
              rw [eqv.injective.eq_iff, Sum.inr.injEq, eq_comm]
            simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, heq_ij,
              sliceTransfer, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
            simp only [eqv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd, hpi, ↓reduceIte, hrsi]
            have h2 : (s + j.1 + 1 = s + i.1 + 2) ↔ j.1 = i.1 + 1 := by omega
            have h3 : (s + j.1 = s) ↔ j.1 = 0 := by omega
            simp only [h2, h3]; split_ifs <;> omega
        have hdet : (1 - sliceTransfer (h + 1) p).det =
            (1 - sliceTransfer s p).det * ((d : ℤ) + 2) := by
          rw [← Matrix.det_submatrix_equiv_self eqv (1 - sliceTransfer (h + 1) p), hblk,
            Matrix.det_fromBlocks_zero₂₁, singleRun_det d]
        have hs1 := (sliceTransfer_one_sub_det_ge_one s p).1
        have hge2 : 2 ≤ (1 - sliceTransfer (h + 1) p).det := by rw [hdet]; nlinarith
        exact ⟨by omega, ⟨fun h1 => by omega, fun hf => absurd (hf (Fin.last h)) htop⟩⟩

private lemma tube_rankOne_great {h : ℕ} :
    (∀ S : Finset (Fin 1 × Fin h),
      (1 - tubeTransfer 1 h Nat.one_pos S).det = 1 → CoParetoAcyclic 1 h Nat.one_pos S) ∧
    (∀ S : Finset (Fin 1 × Fin h), (1 - tubeTransfer 1 h Nat.one_pos S).det ≠ -1) := by
  have hP : ∀ S : Finset (Fin 1 × Fin h),
      tubeTransfer 1 h Nat.one_pos S = sliceTransfer h (compSlice S 0) :=
    fun S => by simp [tubeTransfer, transferPrefix]
  refine ⟨fun S hd => ?_, fun S => by
    rw [hP S]; have := (sliceTransfer_one_sub_det_ge_one h (compSlice S 0)).1; omega⟩
  rw [hP S, (sliceTransfer_one_sub_det_ge_one h _).2] at hd
  rintro ⟨q, hq, cyc, hcyc⟩
  have hns := (hcyc ⟨0, hq⟩).1
  have hf := hd (cyc ⟨0, hq⟩).2
  have hi : (cyc ⟨0, hq⟩).1 = 0 := Subsingleton.elim _ _
  simp [compSlice, (cyc ⟨0, hq⟩).2.2, ← hi, hns] at hf

/-- Height `h = 1` (Loewy length `2`), all `e ≥ 1`: unimodularly great with `2^e - 1` basic NCRs. -/
lemma tube_heightOne_classify {e : ℕ} (he : 0 < e) :
    (∀ S : Finset (Fin e × Fin 1),
      (1 - tubeTransfer e 1 he S).det = 1 → CoParetoAcyclic e 1 he S) ∧
    (∀ S : Finset (Fin e × Fin 1), (1 - tubeTransfer e 1 he S).det ≠ -1) ∧
    (∀ S : Finset (Fin e × Fin 1), CoParetoAcyclic e 1 he S ↔ S.Nonempty) := by
  classical
  have hent : ∀ S : Finset (Fin e × Fin 1),
      tubeTransfer e 1 he S 0 0 = if S = ∅ then (-1 : ℤ) ^ e else 0 := fun S => by
    have step : ∀ k ≤ e, transferPrefix 1 (fun t => compSlice S ⟨t % e, Nat.mod_lt _ he⟩) k 0 0 =
        if ∀ t < k, ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 1)) ∉ S then (-1) ^ k
        else 0 := by
      intro k; induction k with
      | zero => intro _; simp [transferPrefix]
      | succ k ih =>
        intro hk
        simp only [transferPrefix, Matrix.mul_apply, Fin.sum_univ_one, ih (by omega)]
        by_cases hcur : ((⟨k % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 1)) ∈ S
        · have hs0 : sliceTransfer 1 (compSlice S ⟨k % e, Nat.mod_lt _ he⟩) 0 0 = 0 := by
            simp [sliceTransfer, compSlice, hcur]
          rw [hs0, zero_mul, if_neg fun hall => hall k (Nat.lt_succ_self k) hcur]
        · have hs1 : sliceTransfer 1 (compSlice S ⟨k % e, Nat.mod_lt _ he⟩) 0 0 = -1 := by
            simp [sliceTransfer, compSlice, hcur, runStart]
          rw [hs1]
          by_cases hall : ∀ t < k, ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 1)) ∉ S
          · have hall' : ∀ t < k + 1, ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 1)) ∉ S :=
              fun t ht => by
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | h
                · exact hcur
                · exact hall t h
            simp only [if_pos hall, if_pos hall', pow_succ']
          · rw [if_neg hall, mul_zero, if_neg fun h' => hall fun t ht => h' t (by omega)]
    have heq : (∀ t < e, ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 1)) ∉ S) ↔ S = ∅ := by
      refine ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, l⟩ => by
        rw [Subsingleton.elim l 0]
        simpa [Nat.mod_eq_of_lt i.2] using h i.1 i.2,
        fun h _ _ => by simp [h]⟩
    simpa [tubeTransfer, heq] using step e le_rfl
  have hdet : ∀ S : Finset (Fin e × Fin 1),
      (1 - tubeTransfer e 1 he S).det = 1 - if S = ∅ then (-1 : ℤ) ^ e else 0 := fun S => by
    rw [Matrix.det_fin_one]; simp [hent S]
  have hne_ac : ∀ S : Finset (Fin e × Fin 1), S.Nonempty → CoParetoAcyclic e 1 he S := by
    rintro S ⟨⟨i₀, l₀⟩, hmem⟩ ⟨q, hq, cyc, hcyc⟩
    have hstep_i : ∀ t : Fin q,
        (cyc ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩).1.1 = ((cyc t).1.1 + 1) % e := fun t => by
      rcases (hcyc t) with ⟨_, _, a, b, ha1, ha2, hb1, hb2, _, _, _, hw⟩
      have hl : (cyc t).2.1 = 0 := by have := (cyc t).2.2; omega
      have ha : a = 1 := by omega
      have hb : b = 1 := by omega
      have hfst := congrArg (fun z : Fin e × Fin 1 => z.1.1) hw
      dsimp only [tubeCorner] at hfst
      rw [dif_pos (by omega)] at hfst; dsimp only at hfst; rw [hl, add_zero] at hfst
      exact hfst
    have hreach : ∀ d : ℕ, ∃ t : Fin q, (cyc t).1.1 = ((cyc ⟨0, hq⟩).1.1 + d) % e := by
      intro d; induction d with
      | zero => exact ⟨⟨0, hq⟩, (Nat.mod_eq_of_lt (cyc ⟨0, hq⟩).1.2).symm⟩
      | succ d ih =>
        rcases ih with ⟨t, ht⟩
        refine ⟨⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩, ?_⟩
        rw [hstep_i t, ht, Nat.mod_add_mod, add_assoc]
    rcases hreach (i₀.1 + e - (cyc ⟨0, hq⟩).1.1 % e) with ⟨t, ht⟩
    have hi : (cyc t).1 = i₀ := Fin.ext (by
      rw [ht, Nat.mod_eq_of_lt (cyc ⟨0, hq⟩).1.2,
        show (cyc ⟨0, hq⟩).1.1 + (i₀.1 + e - (cyc ⟨0, hq⟩).1.1) = i₀.1 + e by
          have := (cyc ⟨0, hq⟩).1.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
    have heq : cyc t = (i₀, l₀) := Prod.ext hi (Subsingleton.elim _ _)
    exact (hcyc t).1 (heq ▸ hmem)
  have hpow_ne : (-1 : ℤ) ^ e = 1 ∨ (-1 : ℤ) ^ e = -1 := neg_one_pow_eq_or ℤ e
  refine ⟨fun S hd => hne_ac S (Finset.nonempty_iff_ne_empty.mpr fun he0 => by
      rw [hdet S, if_pos he0] at hd; rcases hpow_ne with h1 | h1 <;> omega),
    fun S => by
      rw [hdet S]; rcases hpow_ne with h1 | h1 <;> (by_cases h0 : S = ∅ <;> simp [h0, h1]),
    fun S => ⟨fun hac => Finset.nonempty_iff_ne_empty.mpr fun he0 => by
      have hd := coParetoAcyclic_det_eq_one he Nat.one_pos hac
      rw [hdet S, if_pos he0] at hd; rcases hpow_ne with h1 | h1 <;> omega, hne_ac S⟩⟩

/-- Reduction of `det(1 - tubeTransfer e h he S)` to the upper-left `k × k` block whenever no
complement vertex has second coordinate `≥ k`. -/
private lemma tubeTransfer_det_prefix {e h k : ℕ} (he : 0 < e) (hkh : k ≤ h)
    (S : Finset (Fin e × Fin h))
    (htop : ∀ (i : Fin e) (l : Fin h), k ≤ l.1 → (i, l) ∈ S) :
    (1 - tubeTransfer e h he S).det =
      (1 - transferPrefix k (fun t l =>
        if l < k then compSlice S ⟨t % e, Nat.mod_lt _ he⟩ l else false) e).det := by
  let p : ℕ → ℕ → Bool := fun t => compSlice S ⟨t % e, Nat.mod_lt _ he⟩
  let q : ℕ → ℕ → Bool := fun t l => if l < k then p t l else false
  have hp_hi : ∀ t (l : Fin h), k ≤ l.1 → p t l.1 = false := fun t l hkl => by
    simp [p, compSlice, l.2, htop _ l hkl]
  have hrs_eq : ∀ t l, l < k → runStart (q t) l = runStart (p t) l := by
    intro t l; induction l with
    | zero => intro _; rfl
    | succ l ih =>
      intro hl; simp only [runStart, q, show l < k by omega, ↓reduceIte]
      by_cases hp : p t l = true
      · simp only [hp, ↓reduceIte]; exact ih (by omega)
      · simp [hp]
  have hst_hi : ∀ t (l r : Fin h), k ≤ l.1 → sliceTransfer h (p t) l r = 0 :=
    fun t l r hkl => by simp [sliceTransfer, hp_hi t l hkl]
  have hst_lo : ∀ t (l r : Fin k),
      sliceTransfer h (p t) ⟨l.1, by omega⟩ ⟨r.1, by omega⟩ = sliceTransfer k (q t) l r := by
    intro t l r
    simp only [sliceTransfer, Matrix.of_apply, hrs_eq t l.1 l.2]
    simp only [q, l.2, ↓reduceIte]
  have hpf : ∀ d : ℕ,
      (∀ (l r : Fin h), k ≤ l.1 →
        transferPrefix h p d l r = if d = 0 ∧ r = l then 1 else 0) ∧
      (∀ l r : Fin k,
        transferPrefix h p d ⟨l.1, by omega⟩ ⟨r.1, by omega⟩ = transferPrefix k q d l r) := by
    intro d; induction d with
    | zero => exact ⟨fun l r _ => by simp [transferPrefix, Matrix.one_apply, eq_comm],
        fun l r => by
          simp only [transferPrefix, Matrix.one_apply, Fin.mk.injEq]
          by_cases hlr : l = r
          · subst hlr; simp
          · simp [hlr, Fin.val_ne_of_ne hlr]⟩
    | succ d ih =>
      refine ⟨fun l r hkl => by
          simp [transferPrefix, Matrix.mul_apply, hst_hi d l _ hkl],
        fun l r => ?_⟩
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · simp [transferPrefix, hst_lo 0 l r]
      · simp only [transferPrefix, Matrix.mul_apply]
        let eqv : Fin k ⊕ Fin (h - k) ≃ Fin h := finSumFinEquiv.trans (finCongr (by omega))
        rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
        have h2 : (∑ b : Fin (h - k), sliceTransfer h (p d) ⟨l.1, by omega⟩ (eqv (Sum.inr b)) *
            transferPrefix h p d (eqv (Sum.inr b)) ⟨r.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun b _ => by
            rw [ih.1 _ _ (by simp [eqv]), if_neg (by omega), mul_zero]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : eqv (Sum.inl a) = ⟨a.1, by omega⟩ := Fin.ext (by simp [eqv])
        rw [ha, hst_lo d l a, ih.2 a r]
  let eqv : Fin k ⊕ Fin (h - k) ≃ Fin h := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Matrix.det_submatrix_equiv_self eqv (1 - tubeTransfer e h he S)]
  have hblk : (1 - tubeTransfer e h he S).submatrix eqv eqv = Matrix.fromBlocks
      (1 - transferPrefix k q e)
      (Matrix.of fun a b => (1 - tubeTransfer e h he S) (eqv (Sum.inl a)) (eqv (Sum.inr b)))
      0 1 := by
    ext x y; rcases x with a | a <;> rcases y with b | b
    · have ha : eqv (Sum.inl a) = ⟨a.1, by omega⟩ := Fin.ext (by simp [eqv])
      have hb : eqv (Sum.inl b) = ⟨b.1, by omega⟩ := Fin.ext (by simp [eqv])
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
        eqv.injective.eq_iff, Sum.inl.injEq, tubeTransfer, Matrix.fromBlocks_apply₁₁]
      rw [ha, hb, (hpf e).2 a b]
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, tubeTransfer,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        show eqv (Sum.inr a) ≠ eqv (Sum.inl b) from eqv.injective.ne Sum.inr_ne_inl, ↓reduceIte]
      rw [(hpf e).1 _ _ (by simp [eqv]), if_neg (fun h => he.ne' h.1), sub_zero]
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, tubeTransfer,
        Matrix.fromBlocks_apply₂₂, eqv.injective.eq_iff, Sum.inr.injEq]
      have h0e : transferPrefix h p e (eqv (Sum.inr a)) (eqv (Sum.inr b)) = 0 := by
        rw [(hpf e).1 _ _ (by simp [eqv])]; exact if_neg fun h => he.ne' h.1
      rw [h0e, sub_zero]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Helper constructing a `coParetoStep` witness directly from explicit `(a, b)`. -/
private lemma mk_coParetoEdge {e h : ℕ} {he : 0 < e} {S : Finset (Fin e × Fin h)}
    {u w : Fin e × Fin h} (hu : u ∉ S) (hw : w ∉ S)
    (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ h - u.2.1) (hb1 : 1 ≤ b) (hb2 : b ≤ u.2.1 + 1)
    (hrect : ∀ a' < a, ∀ b' < b, ¬ tubeCovered e h he S u a' b')
    (hR : ∃ b' < b, tubeCovered e h he S u a b')
    (hL : ∃ a' < a, tubeCovered e h he S u a' b)
    (hweq : w = tubeCorner e h he u a b ha1 ha2 hb1) :
    coParetoEdge e h he S u w :=
  ⟨hu, hw, a, b, ha1, ha2, hb1, hb2, hrect, hR, hL, hweq⟩

/-- Bitmask encoding `sliceOfMask m l = m.testBit l` of finite slice patterns. -/
private lemma sliceTransfer_three (m : ℕ) :
    sliceTransfer 3 (Nat.testBit m) =
      !![(if m.testBit 0 then -1 else 0), (if m.testBit 0 then 1 else 0), 0;
         (if m.testBit 1 ∧ m.testBit 0 then -1 else 0),
           (if m.testBit 1 ∧ ¬ m.testBit 0 then -1 else 0), (if m.testBit 1 then 1 else 0);
         (if m.testBit 2 ∧ m.testBit 1 ∧ m.testBit 0 then -1 else 0),
           (if m.testBit 2 ∧ m.testBit 1 ∧ ¬ m.testBit 0 then -1 else 0),
           (if m.testBit 2 ∧ ¬ m.testBit 1 then -1 else 0)] := by
  have h0 := Bool.eq_false_or_eq_true (m.testBit 0)
  have h1 := Bool.eq_false_or_eq_true (m.testBit 1)
  have h2 := Bool.eq_false_or_eq_true (m.testBit 2)
  ext i j; fin_cases i <;> fin_cases j
  all_goals
    dsimp only [sliceTransfer, runStart, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rcases h0 with b0 | b0 <;> rcases h1 with b1 | b1 <;> rcases h2 with b2 | b2 <;>
      simp [b0, b1, b2]

private lemma tube_notGreat_ge_four {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (he4 : 4 ≤ e) (hh3 : 3 ≤ h)
    (mkS : ∀ (k : ℕ), k ≤ h → ∀ (pat : Fin e → ℕ),
      (∀ i l, k ≤ l → (pat i).testBit l = false) →
      let S : Finset (Fin e × Fin h) := Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
      (1 - tubeTransfer e h he S).det =
        (1 - transferPrefix k (fun t => Nat.testBit (pat ⟨t % e, Nat.mod_lt _ he⟩)) e).det) :
    ∃ S : Finset (Fin e × Fin h),
      (1 - tubeTransfer e h he S).det = 1 ∧ ¬ CoParetoAcyclic e h he S := by
  classical
  -- Case 3: `e ≥ 4, h ≥ 3`, split by parity of `e`.
  let G6 : Matrix (Fin 3) (Fin 3) ℤ := sliceTransfer 3 (Nat.testBit 6)
  let G5 : Matrix (Fin 3) (Fin 3) ℤ := sliceTransfer 3 (Nat.testBit 5)
  let G7 : Matrix (Fin 3) (Fin 3) ℤ := sliceTransfer 3 (Nat.testBit 7)
  have hG6 : G6 = !![0, 0, 0; 0, -1, 1; 0, -1, 0] := by
    dsimp [G6]; rw [sliceTransfer_three]; ext i j; fin_cases i <;> fin_cases j <;> simp
      [Nat.testBit]
  have hG5 : G5 = !![-1, 1, 0; 0, 0, 0; 0, 0, -1] := by
    dsimp [G5]; rw [sliceTransfer_three]; ext i j; fin_cases i <;> fin_cases j <;> simp
      [Nat.testBit]
  have hG7 : G7 = !![-1, 1, 0; -1, 0, 1; -1, 0, 0] := by
    dsimp [G7]; rw [sliceTransfer_three]; ext i j; fin_cases i <;> fin_cases j <;> simp
      [Nat.testBit]
  have hG5_even : ∀ d : ℕ, G5 ^ (2 * (d + 1)) * G6 = !![0, 1, -1; 0, 0, 0; 0, -1, 0] := by
    intro d; induction d with
    | zero =>
      rw [Nat.mul_one, sq, mul_assoc, hG5, hG6]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ d ih =>
      rw [show 2 * (d + 2) = 2 + 2 * (d + 1) by omega, pow_add, mul_assoc, ih, sq, hG5]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have htop_cov : ∀ (S : Finset (Fin e × Fin h)) (i : Fin e)
      (ht : ∀ l : Fin h, 3 ≤ l.1 → (i, l) ∈ S) (l0 a : ℕ) (hl : l0 < h),
      l0 + a = 3 → tubeCovered e h he S (i, ⟨l0, hl⟩) a 0 := fun S i ht l0 a hl hsum => by
    by_cases hh3' : h = 3
    · exact Or.inl ⟨by dsimp; omega, rfl⟩
    · exact Or.inr (Or.inr ⟨by dsimp; omega, Nat.zero_le _, by
        have hi' : (⟨(i.1 + 0) % e, Nat.mod_lt _ he⟩ : Fin e) = i :=
          Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
        have hl' : (⟨l0 + a - 0, by omega⟩ : Fin h) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [hi', hl']; exact ht ⟨3, by omega⟩ le_rfl⟩)
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- `e = 2 * m ≥ 4` even: `pat = [6, 5^{e - 2}, 7]`, `det = 1`,
    -- `(e - 1)`-cycle `(0, 1) → (1, 2) → (2, 2) → ⋯ → (e - 2, 2) → (0, 1)`.
    let pat : Fin (m + m) → ℕ := fun i =>
      if i.1 = 0 then 6 else if i.1 = m + m - 1 then 7 else 5
    have hhi : ∀ i l, 3 ≤ l → (pat i).testBit l = false := fun i l hl => by
      dsimp [pat]; split_ifs <;> exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hl))
    let S : Finset (Fin (m + m) × Fin h) :=
      Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
    have hht : ∀ (i : Fin (m + m)) (l : Fin h), 3 ≤ l.1 → (i, l) ∈ S :=
      fun i l hl => by simp [S, hhi i l.1 hl]
    refine ⟨S, ?_, ?_⟩
    · rw [mkS 3 hh3 pat hhi]
      have hmid : ∀ d ≤ m + m - 2,
          transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (m + m), Nat.mod_lt _ he⟩)) (d + 1) =
            G5 ^ d * G6 := by
        intro d; induction d with
        | zero =>
          intro _; simp [transferPrefix, pat, Nat.zero_mod]; rfl
        | succ d ih =>
          intro hd; rw [transferPrefix, ih (by omega), pow_succ', mul_assoc]
          congr 1; have hmod : (d + 1) % (m + m) = d + 1 := Nat.mod_eq_of_lt (by omega)
          simp [pat, hmod, show d + 1 ≠ m + m - 1 by omega]; rfl
      have hfull : transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (m + m), Nat.mod_lt _ he⟩)) (m
        + m) =
          G7 * (G5 ^ (2 * (m - 2 + 1)) * G6) := by
        have htp : ∀ n, transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (m + m), Nat.mod_lt _ he⟩))
            (n + 1) = sliceTransfer 3 (Nat.testBit (pat ⟨n % (m + m), Nat.mod_lt _ he⟩)) *
            transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (m + m), Nat.mod_lt _ he⟩)) n :=
          fun _ => rfl
        have hnn : m + m = (m + m - 2 + 1) + 1 := by omega
        conv_lhs => arg 3; rw [hnn]
        rw [htp]
        rw [hmid (m + m - 2) le_rfl, show m + m - 2 = 2 * (m - 2 + 1) by omega]
        congr 1; have hmod : (m + m - 2 + 1) % (m + m) = m + m - 1 := by
          rw [show m + m - 2 + 1 = m + m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hp1 : pat ⟨(m + m - 2 + 1) % (m + m), Nat.mod_lt _ he⟩ = 7 := by
          have hfe : (⟨(m + m - 2 + 1) % (m + m), Nat.mod_lt _ he⟩ : Fin (m + m)) =
            ⟨m + m - 1, by omega⟩ := Fin.ext hmod
          rw [hfe]; simp [pat, show m + m - 1 ≠ 0 by omega]
        rw [← show m + m - 2 = 2 * (m - 2 + 1) by omega]; exact congrArg _ (congrArg _ hp1)
      rw [hfull, hG5_even (m - 2), hG7]
      have hM : (1 : Matrix (Fin 3) (Fin 3) ℤ) -
          !![-1, 1, 0; -1, 0, 1; -1, 0, 0] * !![0, 1, -1; 0, 0, 0; 0, -1, 0] =
          !![1, 1, -1; 0, 3, -1; 0, 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM, Matrix.det_fin_three]; simp
    · clear hG6 hG5 hG7 hG5_even mkS hhi
      let q := m + m - 1
      have hq : 0 < q := by omega
      let cyc : Fin q → Fin (m + m) × Fin h := fun t =>
        if t.1 = 0 then (⟨0, he⟩, ⟨1, by omega⟩) else (⟨t.1, by omega⟩, ⟨2, by omega⟩)
      refine fun hac => hac ⟨q, hq, cyc, fun t => ?_⟩
      by_cases ht0 : t.1 = 0
      · -- `(0, 1) → (1, 2)` at `(a, b) = (2, 1)`:
        have h1 : (t.1 + 1) % q = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
        have hct : cyc t = (⟨0, he⟩, ⟨1, by omega⟩) := if_pos ht0
        have hcn : cyc ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩ = (⟨1, by omega⟩, ⟨2, by omega⟩) := by
          simp [cyc, h1]
        rw [hct, hcn]
        have hp0 : pat ⟨0, he⟩ = 6 := rfl
        have hp1 : pat ⟨1, by omega⟩ = 5 := by simp [pat, show 1 ≠ m + m - 1 by omega]
        refine mk_coParetoEdge (by simp [S, hp0, Nat.testBit]) (by simp [S, hp1, Nat.testBit])
          2 1 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
          (fun a' ha' b' hb' hcv => ?_)
          ⟨0, by omega, htop_cov S ⟨0, he⟩ (hht _) 1 2 (by omega) rfl⟩
          ⟨1, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
            have : (⟨1 % (m + m), Nat.mod_lt _ he⟩ : Fin (m + m)) = ⟨1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            simp [this, S, hp1, Nat.testBit]⟩)⟩
          (by simp [tubeCorner, Nat.mod_eq_of_lt (by omega : 1 < m + m)])
        have : (a' = 0 ∨ a' = 1) ∧ b' = 0 := by omega
        rcases this with ⟨rfl | rfl, rfl⟩ <;> rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
          first | (dsimp at ha; omega) | (dsimp at hb; omega) | simp [S, hp0, Nat.testBit] at hm
      · by_cases htl : t.1 + 1 < q
        · -- `(t, 2) → (t + 1, 2)` at `(a, b) = (1, 1)` (`1 ≤ t ≤ e - 3`, `pat (t + 1) = 5`):
          have h1 : (t.1 + 1) % q = t.1 + 1 := Nat.mod_eq_of_lt htl
          have hct : cyc t = (⟨t.1, by omega⟩, ⟨2, by omega⟩) := if_neg ht0
          have hcn : cyc ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩ =
              (⟨t.1 + 1, by omega⟩, ⟨2, by omega⟩) := by simp [cyc, h1]
          rw [hct, hcn]
          have hpt : pat ⟨t.1, by omega⟩ = 5 := by simp [pat, ht0, show t.1 ≠ m + m - 1 by omega]
          have hpn : pat ⟨t.1 + 1, by omega⟩ = 5 := by
            simp [pat, show t.1 + 1 ≠ m + m - 1 by omega]
          have hmn : (⟨(t.1 + 1) % (m + m), Nat.mod_lt _ he⟩ : Fin (m + m)) = ⟨t.1 + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          refine mk_coParetoEdge (by simp [S, hpt, Nat.testBit]) (by simp [S, hpn, Nat.testBit])
            1 1 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
            (fun a' ha' b' hb' hcv => ?_)
            ⟨0, by omega, htop_cov S _ (hht _) 2 1 (by omega) rfl⟩
            ⟨0, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
              dsimp only; rw [hmn]; simp [S, hpn, Nat.testBit]⟩)⟩
            (by simp only [tubeCorner, show (1 : ℕ) ≠ 2 + 1 by omega, ↓reduceDIte];
                exact Prod.ext hmn.symm rfl)
          have : a' = 0 ∧ b' = 0 := by omega
          rcases this with ⟨rfl, rfl⟩; rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
            first | (dsimp at ha; omega) | (dsimp at hb; omega) |
              simp [S, hpt, Nat.testBit, Nat.mod_eq_of_lt (by omega : t.1 < m + m)] at hm
        · -- `(e - 2, 2) → (0, 1)` at `(a, b) = (1, 2)` (`pat (e - 1) = 7, pat 0 = 6`):
          have hte : t.1 = m + m - 2 := by have := t.2; omega
          have h1 : (t.1 + 1) % q = 0 := by
            rw [show t.1 + 1 = q by omega, Nat.mod_self]
          have hct : cyc t = (⟨m + m - 2, by omega⟩, ⟨2, by omega⟩) := by
            simp [cyc, hte, show m + m - 2 ≠ 0 by omega]
          have hcn : cyc ⟨(t.1 + 1) % q, Nat.mod_lt _ hq⟩ = (⟨0, he⟩, ⟨1, by omega⟩) := by
            simp [cyc, h1]
          rw [hct, hcn]
          have hpt : pat ⟨m + m - 2, by omega⟩ = 5 := by
            simp [pat, show m + m - 2 ≠ 0 by omega, show m + m - 2 ≠ m + m - 1 by omega]
          have hm1 : (⟨(m + m - 2 + 1) % (m + m), Nat.mod_lt _ he⟩ : Fin (m + m)) =
              ⟨m + m - 1, by omega⟩ := Fin.ext (by
            rw [show m + m - 2 + 1 = m + m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
          have hm2 : (⟨(m + m - 2 + 2) % (m + m), Nat.mod_lt _ he⟩ : Fin (m + m)) = ⟨0, he⟩ :=
            Fin.ext (by dsimp only; rw [show m + m - 2 + 2 = m + m by omega, Nat.mod_self])
          refine mk_coParetoEdge (by simp [S, hpt, Nat.testBit])
            (by simp [S, pat, Nat.testBit])
            1 2 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
            (fun a' ha' b' hb' hcv => ?_)
            ⟨0, by omega, htop_cov S _ (hht _) 2 1 (by omega) rfl⟩
            ⟨0, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega,
              by simp [hm2, S, pat, Nat.testBit]⟩)⟩
            (by simp [tubeCorner, hm2])
          have : a' = 0 ∧ (b' = 0 ∨ b' = 1) := by omega
          rcases this with ⟨rfl, rfl | rfl⟩ <;> rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
          · dsimp at ha; omega
          · dsimp at hb; omega
          · simp [S, hpt, Nat.testBit, Nat.mod_eq_of_lt (by omega : m + m - 2 < m + m)] at hm
          · dsimp at ha; omega
          · dsimp at hb; omega
          · simp [hm1, S, pat, show m + m - 1 ≠ 0 by omega, Nat.testBit] at hm
  · -- `e = 2 * m + 1 ≥ 5` odd (`m ≥ 2`): `pat = [6, 6, 6, 5^{e - 4}, 7]`, `det = 1`,
    -- `(e - 2)`-cycle `(0, 2) → (2, 1) → (4, 0) → (5, 0) → ⋯ → (e - 1, 0) → (0, 2)`.
    let pat : Fin (2 * m + 1) → ℕ := fun i =>
      if i.1 < 3 then 6 else if i.1 = 2 * m then 7 else 5
    have hhi : ∀ i l, 3 ≤ l → (pat i).testBit l = false := fun i l hl => by
      dsimp [pat]; split_ifs <;> exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hl))
    let S : Finset (Fin (2 * m + 1) × Fin h) :=
      Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
    have hht : ∀ (i : Fin (2 * m + 1)) (l : Fin h), 3 ≤ l.1 → (i, l) ∈ S :=
      fun i l hl => by simp [S, hhi i l.1 hl]
    refine ⟨S, ?_, ?_⟩
    · rw [mkS 3 hh3 pat hhi]
      have h3 : transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (2 * m + 1), Nat.mod_lt _ he⟩)) 3 =
          G6 * (G6 * G6) := by
        simp only [transferPrefix, Matrix.mul_one]
        have h0 : pat ⟨0 % (2 * m + 1), Nat.mod_lt _ he⟩ = 6 := by simp [pat]
        have h1 : pat ⟨1 % (2 * m + 1), Nat.mod_lt _ he⟩ = 6 := by
          simp [pat, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
        have h2 : pat ⟨2 % (2 * m + 1), Nat.mod_lt _ he⟩ = 6 := by
          simp [pat, Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)]
        rw [h0, h1, h2]
      have hG63 : G6 * (G6 * G6) = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
        rw [hG6]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
      have hmid : ∀ d ≤ 2 * m - 3,
          transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (2 * m + 1), Nat.mod_lt _ he⟩)) (d + 3) =
            G5 ^ d * (G6 * (G6 * G6)) := by
        intro d; induction d with
        | zero => intro _; rw [pow_zero, one_mul]; exact h3
        | succ d ih =>
          intro hd; rw [show d + 1 + 3 = (d + 3) + 1 by omega, transferPrefix, ih (by omega),
            pow_succ', mul_assoc]; congr 1
          have hm : (d + 3) % (2 * m + 1) = d + 3 := Nat.mod_eq_of_lt (by omega)
          simp [pat, hm, show ¬ d + 3 < 3 by omega, show d + 3 ≠ 2 * m by omega]; rfl
      have hG5_odd : ∀ d : ℕ,
          G5 ^ (2 * d + 1) * !![0, 0, 0; 0, 1, 0; 0, 0, 1] = !![0, 1, 0; 0, 0, 0; 0, 0, -1] := by
        intro d; induction d with
        | zero =>
          rw [Nat.mul_zero, zero_add, pow_one, hG5]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ d ih =>
          rw [show 2 * (d + 1) + 1 = 2 + (2 * d + 1) by omega, pow_add, mul_assoc, ih, sq, hG5]
          ext i j; fin_cases i <;> fin_cases j <;> simp
      have hfull : transferPrefix 3 (fun t => Nat.testBit (pat ⟨t % (2 * m + 1), Nat.mod_lt _ he⟩))
          (2 * m + 1) = G7 * !![0, 1, 0; 0, 0, 0; 0, 0, -1] := by
        have hnn : 2 * m + 1 = (2 * m - 3 + 3) + 1 := by omega
        conv_lhs => arg 3; rw [hnn]
        rw [transferPrefix]
        rw [hmid (2 * m - 3) le_rfl, hG63, show 2 * m - 3 = 2 * (m - 2) + 1 by omega,
          hG5_odd (m - 2)]; congr 1
        have hm : (2 * m - 3 + 3) % (2 * m + 1) = 2 * m := by
          rw [show 2 * m - 3 + 3 = 2 * m by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hp1 : pat ⟨(2 * m - 3 + 3) % (2 * m + 1), Nat.mod_lt _ he⟩ = 7 := by
          have hfe : (⟨(2 * m - 3 + 3) % (2 * m + 1), Nat.mod_lt _ he⟩ : Fin (2 * m + 1)) =
            ⟨2 * m, by omega⟩ := Fin.ext hm
          rw [hfe]; simp [pat, show ¬ 2 * m < 3 by omega]
        rw [← show 2 * m - 3 = 2 * (m - 2) + 1 by omega]; exact congrArg _ (congrArg _ hp1)
      rw [hfull, hG7]
      have hM : (1 : Matrix (Fin 3) (Fin 3) ℤ) -
          !![-1, 1, 0; -1, 0, 1; -1, 0, 0] * !![0, 1, 0; 0, 0, 0; 0, 0, -1] =
          !![1, 1, 0; 0, 2, 1; 0, 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM, Matrix.det_fin_three]; simp
    · clear hG6 hG5 hG7 hG5_even mkS hhi
      let q := 2 * m - 1
      have hq : 0 < q := by omega
      have hq_def : q = 2 * m - 1 := rfl
      let cyc : Fin q → Fin (2 * m + 1) × Fin h := fun t =>
        if t.1 = 0 then (⟨0, he⟩, ⟨2, by omega⟩)
        else if t.1 = 1 then (⟨2, by omega⟩, ⟨1, by omega⟩)
        else (⟨t.1 + 2, by have := t.2; omega⟩, ⟨0, hh⟩)
      have hmk : ∀ (k : ℕ) (hk : k < 2 * m + 1),
          (⟨k % (2 * m + 1), Nat.mod_lt _ he⟩ : Fin (2 * m + 1)) = ⟨k, hk⟩ :=
        fun k hk => Fin.ext (Nat.mod_eq_of_lt hk)
      refine fun hac => hac ⟨q, hq, cyc, fun t => ?_⟩
      by_cases ht0 : t.1 = 0
      · -- `(0, 2) → (2, 1)` at `(a, b) = (1, 2)`:
        have h1 : (t.1 + 1) % q = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
        rw [show cyc t = (⟨0, he⟩, ⟨2, by omega⟩) from if_pos ht0,
          show cyc ⟨(t.1 + 1) % q, _⟩ = (⟨2, by omega⟩, ⟨1, by omega⟩) by simp [cyc, h1]]
        refine mk_coParetoEdge (by simp [S, pat, Nat.testBit]) (by simp [S, pat, Nat.testBit])
          1 2 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
          (fun a' ha' b' hb' hcv => ?_)
          ⟨0, by omega, htop_cov S _ (hht _) 2 1 (by omega) rfl⟩
          ⟨0, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega,
            by simp [hmk 2 (by omega), S, pat, Nat.testBit]⟩)⟩
          (by simp [tubeCorner, hmk 2 (by omega)])
        have : a' = 0 ∧ (b' = 0 ∨ b' = 1) := by omega
        rcases this with ⟨rfl, rfl | rfl⟩ <;> rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
          first | (dsimp at ha; omega) | (dsimp at hb; omega) |
            simp [hmk 1 (by omega), S, pat, Nat.testBit] at hm
      · by_cases ht1 : t.1 = 1
        · -- `(2, 1) → (4, 0)` at `(a, b) = (1, 2)` (`pat 2 = 6, pat 3 = 5, pat 4 ∈ {5, 7}`):
          have h1 : (t.1 + 1) % q = 2 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
          rw [show cyc t = (⟨2, by omega⟩, ⟨1, by omega⟩) by simp [cyc, ht1],
            show cyc ⟨(t.1 + 1) % q, _⟩ = (⟨4, by omega⟩, ⟨0, hh⟩) by simp [cyc, h1]]
          have hp3 : pat ⟨3, by omega⟩ = 5 := by simp [pat, show 3 ≠ 2 * m by omega]
          have hp4 : (pat ⟨4, by omega⟩).testBit 0 = true := by
            dsimp [pat]; split_ifs <;> simp [Nat.testBit]
          refine mk_coParetoEdge (by simp [S, pat, Nat.testBit]) (by simp [S, hp4])
            1 2 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
            (fun a' ha' b' hb' hcv => ?_)
            ⟨1, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega,
              by simp [hmk 3 (by omega), S, hp3, Nat.testBit]⟩)⟩
            ⟨0, by omega, Or.inr (Or.inl rfl)⟩
            (by simp [tubeCorner, hmk 4 (by omega)])
          have : a' = 0 ∧ (b' = 0 ∨ b' = 1) := by omega
          rcases this with ⟨rfl, rfl | rfl⟩ <;> rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
            first | (dsimp at ha; omega) | (dsimp at hb; omega) |
              simp [hmk 2 (by omega), hmk 3 (by omega), S, pat, show 3 ≠ 2 * m by omega,
                Nat.testBit] at hm
        · by_cases htl : t.1 + 1 < q
          · -- `(t + 2, 0) → (t + 3, 0)` at `(a, b) = (1, 1)` (`pat (t + 2) = 5`):
            have h1 : (t.1 + 1) % q = t.1 + 1 := Nat.mod_eq_of_lt htl
            rw [show cyc t = (⟨t.1 + 2, by have := t.2; omega⟩, ⟨0, hh⟩) by simp [cyc, ht0, ht1],
              show cyc ⟨(t.1 + 1) % q, _⟩ = (⟨t.1 + 3, by omega⟩, ⟨0, hh⟩) by
                dsimp only [cyc]; rw [if_neg (by omega), if_neg (by omega)]
                exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl]
            have hpt : pat ⟨t.1 + 2, by have := t.2; omega⟩ = 5 := by
              simp [pat, show ¬ t.1 + 2 < 3 by omega, show t.1 + 2 ≠ 2 * m by omega]
            have hpn : (pat ⟨t.1 + 3, by omega⟩).testBit 0 = true := by
              dsimp [pat]; split_ifs <;> simp [Nat.testBit]
            refine mk_coParetoEdge (by simp [S, hpt, Nat.testBit]) (by simp [S, hpn])
              1 1 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
              (fun a' ha' b' hb' hcv => ?_)
              ⟨0, by omega, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega,
                by simp [hmk (t.1 + 2) (by omega), S, hpt, Nat.testBit]⟩)⟩
              ⟨0, by omega, Or.inr (Or.inl rfl)⟩
              (by simp [tubeCorner, show t.1 + 2 + 1 = t.1 + 3 by omega,
                hmk (t.1 + 3) (by omega)])
            have : a' = 0 ∧ b' = 0 := by omega
            rcases this with ⟨rfl, rfl⟩; rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
              first | (dsimp at ha; omega) | (dsimp at hb; omega) |
                simp [hmk (t.1 + 2) (by omega), S, hpt, Nat.testBit] at hm
          · -- `(2 * m, 0) → (0, 2)` at `(a, b) = (3, 1)` (`pat (2 * m) = 7, pat 0 = 6`):
            have hte : t.1 = 2 * m - 2 := by have := t.2; omega
            have h1 : (t.1 + 1) % q = 0 := by rw [show t.1 + 1 = q by omega, Nat.mod_self]
            rw [show cyc t = (⟨2 * m, by omega⟩, ⟨0, hh⟩) by
                simp [cyc, hte, show 2 * m - 2 ≠ 0 by omega, show 2 * m - 2 ≠ 1 by omega, show 2 *
                  m - 2 + 2 = 2 * m by omega],
              show cyc ⟨(t.1 + 1) % q, _⟩ = (⟨0, he⟩, ⟨2, by omega⟩) by simp [cyc, h1]]
            have hpt : pat ⟨2 * m, by omega⟩ = 7 := by simp [pat, show ¬ 2 * m < 3 by omega]
            have hm0 : (⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ he⟩ : Fin (2 * m + 1)) = ⟨0, he⟩ :=
              Fin.ext (Nat.mod_self _)
            refine mk_coParetoEdge (by simp [S, hpt, Nat.testBit])
              (by simp [S, pat, Nat.testBit])
              3 1 (by omega) (by dsimp; omega) (by omega) (by dsimp; omega)
              (fun a' ha' b' hb' hcv => ?_)
              ⟨0, by omega, htop_cov S _ (hht _) 0 3 hh rfl⟩
              ⟨0, by omega, Or.inr (Or.inl rfl)⟩
              (by simp [tubeCorner, Nat.mod_self])
            have : (a' = 0 ∨ a' = 1 ∨ a' = 2) ∧ b' = 0 := by omega
            rcases this with ⟨rfl | rfl | rfl, rfl⟩ <;>
              rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
              first | (dsimp at ha; omega) | (dsimp at hb; omega) |
                (simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, add_zero,
                  hmk (2 * m) (by omega)] at hm; simp [hpt, Nat.testBit] at hm)

/-- All non-great stable tubes possess a faithful PNCR (`det = +1`) that is NOT an NCR:
`(e = 2, h ≥ 4)`, `(e = 3, h ≥ 4)`, and `(e ≥ 4, h ≥ 3)`. -/
private lemma tube_notGreat_of_outside {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (hout : ¬ (e = 1 ∨ h ≤ 2 ∨ (e = 2 ∧ h = 3) ∨ (e = 3 ∧ h = 3))) :
    ∃ S : Finset (Fin e × Fin h),
      (1 - tubeTransfer e h he S).det = 1 ∧ ¬ CoParetoAcyclic e h he S := by
  classical
  have mkS : ∀ (k : ℕ) (hkh : k ≤ h) (pat : Fin e → ℕ),
      (∀ i l, k ≤ l → (pat i).testBit l = false) →
      let S : Finset (Fin e × Fin h) := Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
      (1 - tubeTransfer e h he S).det =
        (1 - transferPrefix k (fun t => Nat.testBit (pat ⟨t % e, Nat.mod_lt _ he⟩)) e).det := by
    intro k hkh pat hhi S
    rw [tubeTransfer_det_prefix he hkh S fun i l hkl => by simp [S, hhi i l.1 hkl]]
    congr 2
    have hfn : (fun (t l : ℕ) => if l < k then compSlice S ⟨t % e, Nat.mod_lt _ he⟩ l else false) =
        fun t => Nat.testBit (pat ⟨t % e, Nat.mod_lt _ he⟩) := by
      funext t l
      by_cases hlk : l < k
      · simp only [hlk, ↓reduceIte, compSlice, show l < h by omega, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases (pat ⟨t % e, Nat.mod_lt _ he⟩).testBit l <;> simp
      · simp [hlk, hhi _ l (by omega)]
    rw [hfn]
  have hcases : (e = 2 ∧ 4 ≤ h) ∨ (e = 3 ∧ 4 ≤ h) ∨ (4 ≤ e ∧ 3 ≤ h) := by omega
  rcases hcases with ⟨rfl, hh4⟩ | ⟨rfl, hh4⟩ | ⟨he4, hh3⟩
  · -- Case 1: `e = 2, h ≥ 4`, complement `T_0 = {1, 2, 3}` (mask 14), `T_1 = {0, 1, 3}` (mask 11),
    -- `det(I_4 - φ(11) φ(14)) = 1`, self-loop `(0, 1) → (0, 1)` at `(a, b) = (2, 2)`.
    let pat : Fin 2 → ℕ := ![14, 11]
    have hhi : ∀ (i : Fin 2) l, 4 ≤ l → (pat i).testBit l = false := fun i l hl => by
      fin_cases i <;> exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num [pat])
        (Nat.pow_le_pow_right (by norm_num) hl))
    let S : Finset (Fin 2 × Fin h) := Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
    refine ⟨S, ?_, ?_⟩
    · rw [mkS 4 hh4 pat hhi]
      let P := transferPrefix 4 (fun t => Nat.testBit (pat ⟨t % 2, by omega⟩)) 2
      have hP : 1 - P = !![1, 1, -1, 0; 0, 2, 0, -1; 0, 0, 1, 0; 0, -1, 0, 1] := by
        ext i j; simp only [P, transferPrefix, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp [sliceTransfer, runStart, pat, Nat.testBit]
      change (1 - P).det = 1; rw [hP]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove]
    · let u₀ : Fin 2 × Fin h := (0, ⟨1, by omega⟩)
      have hu₀ : u₀ ∉ S := by simp [S, u₀, pat, Nat.testBit]
      refine fun hac => hac ⟨1, Nat.one_pos, fun _ => u₀, fun _ =>
        mk_coParetoEdge hu₀ hu₀ 2 2 (by omega) (by dsimp [u₀]; omega) (by omega) (by simp [u₀])
          (fun a' ha' b' hb' hcv => ?_)
          ⟨1, by omega, Or.inr (Or.inr ⟨by dsimp [u₀]; omega, by simp [u₀], ?_⟩)⟩
          ⟨0, by omega, Or.inr (Or.inl rfl)⟩
          (by simp [tubeCorner, u₀])⟩
      · rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
        · dsimp [u₀] at ha; omega
        · dsimp [u₀] at hb; omega
        · have : (a' = 0 ∨ a' = 1) ∧ (b' = 0 ∨ b' = 1) := by omega
          rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;>
            simp [S, u₀, pat, Nat.testBit] at hm
      · simp [S, u₀, pat, Nat.testBit]
  · -- Case 2: `e = 3, h ≥ 4`, masks `.[14, 13, 15]` (`T = [{1,2,3}, {0,2,3}, {0,1,2,3}]`),
    -- `det = 1`, 3-cycle `(0, 1) → (2, 0) → (0, 3) → (0, 1)`.
    let pat : Fin 3 → ℕ := ![14, 13, 15]
    have hhi : ∀ (i : Fin 3) l, 4 ≤ l → (pat i).testBit l = false := fun i l hl => by
      fin_cases i <;> exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num [pat])
        (Nat.pow_le_pow_right (by norm_num) hl))
    let S : Finset (Fin 3 × Fin h) := Finset.univ.filter fun u => ¬ (pat u.1).testBit u.2.1
    refine ⟨S, ?_, ?_⟩
    · rw [mkS 4 hh4 pat hhi]
      let P := transferPrefix 4 (fun t => Nat.testBit (pat ⟨t % 3, by omega⟩)) 3
      have hP : 1 - P = !![1, -1, 1, 0; 0, 0, 1, 1; 0, -2, 2, 1; 0, -1, 1, 1] := by
        ext i j; simp only [P, transferPrefix, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp [sliceTransfer, runStart, pat, Nat.testBit]
      change (1 - P).det = 1; rw [hP, Matrix.det_succ_column_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove]
    · let cyc : Fin 3 → Fin 3 × Fin h := ![(0, ⟨1, by omega⟩), (2, ⟨0, by omega⟩),
        (0, ⟨3, by omega⟩)]
      refine fun hac => hac ⟨3, by omega, cyc, fun t => ?_⟩
      fin_cases t
      · -- `(0, 1) → (2, 0)` at `(a, b) = (1, 2)`:
        refine mk_coParetoEdge (by simp [S, cyc, pat, Nat.testBit])
          (by simp [S, cyc, pat, Nat.testBit]) 1 2 (by omega) (by dsimp [cyc]; omega) (by omega)
          (by simp [cyc]) (fun a' ha' b' hb' hcv => ?_)
          ⟨1, by omega, Or.inr (Or.inr ⟨by dsimp [cyc]; omega, by simp [cyc],
            by simp [S, cyc, pat, Nat.testBit]⟩)⟩
          ⟨0, by omega, Or.inr (Or.inl rfl)⟩ (by simp [tubeCorner, cyc])
        have : a' = 0 ∧ (b' = 0 ∨ b' = 1) := by omega
        rcases this with ⟨rfl, rfl | rfl⟩ <;> rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
          first | (dsimp [cyc] at ha; omega) | (dsimp [cyc] at hb; omega) | simp [S, cyc, pat,
            Nat.testBit] at hm
      · -- `(2, 0) → (0, 3)` at `(a, b) = (4, 1)`:
        refine mk_coParetoEdge (by simp [S, cyc, pat, Nat.testBit])
          (by simp [S, cyc, pat, Nat.testBit]) 4 1 (by omega) (by dsimp [cyc]; omega) (by omega)
          (by simp [cyc]) (fun a' ha' b' hb' hcv => ?_)
          ⟨0, by omega, by
            by_cases hh4' : h = 4
            · exact Or.inl ⟨by dsimp [cyc]; omega, rfl⟩
            · exact Or.inr (Or.inr ⟨by dsimp [cyc]; omega, by simp [cyc],
                by simp [S, cyc, pat, Nat.testBit]⟩)⟩
          ⟨0, by omega, Or.inr (Or.inl rfl)⟩ (by simp [tubeCorner, cyc])
        have : (a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3) ∧ b' = 0 := by omega
        rcases this with ⟨rfl | rfl | rfl | rfl, rfl⟩ <;>
          rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
          first | (dsimp [cyc] at ha; omega) | (dsimp [cyc] at hb; omega) | simp [S, cyc, pat,
            Nat.testBit] at hm
      · -- `(0, 3) → (0, 1)` at `(a, b) = (1, 3)`:
        refine mk_coParetoEdge (by simp [S, cyc, pat, Nat.testBit])
          (by simp [S, cyc, pat, Nat.testBit]) 1 3 (by omega) (by dsimp [cyc]; omega) (by omega)
          (by simp [cyc]) (fun a' ha' b' hb' hcv => ?_)
          ⟨0, by omega, by
            by_cases hh4' : h = 4
            · exact Or.inl ⟨by dsimp [cyc]; omega, rfl⟩
            · exact Or.inr (Or.inr ⟨by dsimp [cyc]; omega, by simp [cyc],
                by simp [S, cyc, pat, Nat.testBit]⟩)⟩
          ⟨0, by omega, Or.inr (Or.inr ⟨by dsimp [cyc]; omega, by simp [cyc],
            by simp [S, cyc, pat, Nat.testBit]⟩)⟩
          (by simp [tubeCorner, cyc])
        have : a' = 0 ∧ (b' = 0 ∨ b' = 1 ∨ b' = 2) := by omega
        rcases this with ⟨rfl, rfl | rfl | rfl⟩ <;>
          rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩ <;>
          first | (dsimp [cyc] at ha; omega) | (dsimp [cyc] at hb; omega) | simp [S, cyc, pat,
            Nat.testBit] at hm
  · exact tube_notGreat_ge_four he hh he4 hh3 mkS
/-- Type-`A_2` positive-root column vectors `c_0 = (1, 0), c_1 = (1, 1), c_2 = (0, 1)`. -/
private def a2Root : Fin 3 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![1, 1]
  | 2 => ![0, 1]

/-- Entrywise absolute value of a `3 × 3` integer matrix. -/
private def absMat3 (R : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => |R i j|

/-- A `3 × 3` signed partial-permutation representation of a `2 × 2` matrix `M` on `a2Root`. -/
private def IsA2Rep (M : Matrix (Fin 2) (Fin 2) ℤ) (R : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  (∀ j : Fin 3, (∀ i : Fin 3, R i j = 0) ∨
    ∃ i : Fin 3, (R i j = 1 ∨ R i j = -1) ∧ ∀ i', i' ≠ i → R i' j = 0) ∧
  (∀ j : Fin 3, M.mulVec (a2Root j) = ∑ i : Fin 3, R i j • a2Root i)

private lemma isA2Rep_one : IsA2Rep 1 1 :=
  ⟨fun j => Or.inr ⟨j, Or.inl (Matrix.one_apply_eq j),
      fun i' h => Matrix.one_apply_ne h⟩,
    fun j => by fin_cases j <;> ext r <;> simp [Matrix.one_apply, Fin.sum_univ_three]⟩

private lemma isA2Rep_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℤ}
    (h₁ : IsA2Rep M₁ R₁) (h₂ : IsA2Rep M₂ R₂) :
    IsA2Rep (M₁ * M₂) (R₁ * R₂) ∧ absMat3 (R₁ * R₂) = absMat3 R₁ * absMat3 R₂ := by
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · rcases h₂.1 j with hz | ⟨k, hsk, hzk⟩
    · exact Or.inl fun i => by simp [Matrix.mul_apply, hz]
    · have hcol : ∀ i, (R₁ * R₂) i j = R₁ i k * R₂ k j := fun i => by
        rw [Matrix.mul_apply, Finset.sum_eq_single k
          (fun t _ ht => by rw [hzk t ht, mul_zero]) (fun h => absurd (Finset.mem_univ k) h)]
      rcases h₁.1 k with hz1 | ⟨i, hsi, hzi⟩
      · exact Or.inl fun i => by rw [hcol i, hz1 i, zero_mul]
      · refine Or.inr ⟨i, ?_, fun i' hi' => by rw [hcol i', hzi i' hi', zero_mul]⟩
        rw [hcol i]; rcases hsi with h | h <;> rcases hsk with h' | h' <;> simp [h, h']
  · rw [← Matrix.mulVec_mulVec, h₂.2 j]
    have c0 := h₁.2 0; have c1 := h₁.2 1; have c2 := h₁.2 2
    rw [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, c0, c1, c2]
    ext r; simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply]; ring1
  · ext i j; simp only [absMat3, Matrix.of_apply, Matrix.mul_apply]
    rcases h₂.1 j with hz | ⟨k, _, hzk⟩
    · simp [hz]
    · rw [Finset.sum_eq_single k (fun t _ ht => by rw [hzk t ht, mul_zero])
          (fun h => absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single k (fun t _ ht => by rw [hzk t ht, abs_zero, mul_zero])
          (fun h => absurd (Finset.mem_univ k) h), abs_mul]

/-- The `4` slice matrices and their `3 × 3` signed root matrices at height `h = 2` (`L = 3`). -/
private def g2Mat : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 0
  | 1 => !![-1, 1; 0, 0]
  | 2 => !![0, 0; 0, -1]
  | 3 => !![-1, 1; -1, 0]

private def r2Mat : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 0
  | 1 => !![-1, 0, 1; 0, 0, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 0; 0, -1, -1]
  | 3 => !![0, 0, 1; -1, 0, 0; 0, -1, 0]

private lemma g2_isA2Rep (m : Fin 4) : IsA2Rep (g2Mat m) (r2Mat m) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases m <;> fin_cases j
    · exact Or.inl fun i => rfl
    · exact Or.inl fun i => rfl
    · exact Or.inl fun i => rfl
    · exact Or.inr ⟨0, Or.inr rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inl fun i => by fin_cases i <;> rfl
    · exact Or.inr ⟨0, Or.inl rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inl fun i => by fin_cases i <;> rfl
    · exact Or.inr ⟨2, Or.inr rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inr ⟨2, Or.inr rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inr ⟨1, Or.inr rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inr ⟨2, Or.inr rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
    · exact Or.inr ⟨0, Or.inl rfl, fun i' h => by fin_cases i' <;> first | exact absurd rfl h | rfl⟩
  · fin_cases m <;> fin_cases j <;> ext r <;> fin_cases r <;>
      simp [g2Mat, r2Mat, a2Root, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Rank-`1` trace/determinant identity for every singular `IsA2Rep M R`: `R` is supported on a
single row `i₀`, whence `tr(R) ∈ {-1, 0, 1}`, `tr(|R|) = |tr(R)|`, `det(1 - M) = 1 - tr(R)`,
and `(tr(R) = 0 → |R|^2 = 0)`. -/
private lemma isA2Rep_det_zero {M : Matrix (Fin 2) (Fin 2) ℤ} {R : Matrix (Fin 3) (Fin 3) ℤ}
    (hR : IsA2Rep M R) (hdet : M.det = 0) :
    ∃ i₀ : Fin 3, (∀ i, i ≠ i₀ → ∀ j, R i j = 0) ∧
      (R i₀ i₀ = -1 ∨ R i₀ i₀ = 0 ∨ R i₀ i₀ = 1) ∧
      R.trace = R i₀ i₀ ∧ (absMat3 R).trace = |R i₀ i₀| ∧
      (1 - M).det = 1 - R i₀ i₀ ∧ (R i₀ i₀ = 0 → absMat3 R * absMat3 R = 0) := by
  have hno2 : ∀ (j₁ j₂ i₁ i₂ : Fin 3), i₁ ≠ i₂ →
      (R i₁ j₁ = 1 ∨ R i₁ j₁ = -1) → (∀ i', i' ≠ i₁ → R i' j₁ = 0) →
      (R i₂ j₂ = 1 ∨ R i₂ j₂ = -1) → (∀ i', i' ≠ i₂ → R i' j₂ = 0) → False := by
    intro j₁ j₂ i₁ i₂ hne hs1 hz1 hs2 hz2
    have hv1 : M.mulVec (a2Root j₁) = R i₁ j₁ • a2Root i₁ := by
      rw [hR.2 j₁, Finset.sum_eq_single i₁ (fun t _ ht => by rw [hz1 t ht, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h)]
    have hv2 : M.mulVec (a2Root j₂) = R i₂ j₂ • a2Root i₂ := by
      rw [hR.2 j₂, Finset.sum_eq_single i₂ (fun t _ ht => by rw [hz2 t ht, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h)]
    let B : Matrix (Fin 2) (Fin 2) ℤ := (Matrix.of ![a2Root j₁, a2Root j₂]).transpose
    have hMB : (M * B).det = R i₁ j₁ * R i₂ j₂ *
        (a2Root i₁ 0 * a2Root i₂ 1 - a2Root i₁ 1 * a2Root i₂ 0) := by
      have c10 := congrFun hv1 0; have c11 := congrFun hv1 1
      have c20 := congrFun hv2 0; have c21 := congrFun hv2 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        at c10 c11 c20 c21
      rw [Matrix.det_fin_two]
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [c10, c11, c20, c21]; ring1
    rw [Matrix.det_mul, hdet, zero_mul] at hMB
    have hd_ne : a2Root i₁ 0 * a2Root i₂ 1 - a2Root i₁ 1 * a2Root i₂ 0 ≠ 0 := by
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | simp [a2Root]
    have hs_ne : R i₁ j₁ * R i₂ j₂ ≠ 0 := by
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> simp [h1, h2]
    exact mul_ne_zero hs_ne hd_ne hMB.symm
  have hrow : ∃ i₀ : Fin 3, ∀ i, i ≠ i₀ → ∀ j, R i j = 0 := by
    by_cases hall : ∀ j i : Fin 3, R i j = 0
    · exact ⟨0, fun i _ j => hall j i⟩
    · have hex : ∃ j i : Fin 3, R i j ≠ 0 := by
        by_contra hn; exact hall fun j i => by by_contra h; exact hn ⟨j, i, h⟩
      rcases hex with ⟨j₀, i₀, hne0⟩
      rcases hR.1 j₀ with hz | ⟨i₁, hs1, hz1⟩
      · exact absurd (hz i₀) hne0
      · have hi : i₀ = i₁ := by by_contra h; exact hne0 (hz1 i₀ h)
        subst hi
        refine ⟨i₀, fun i hi j => ?_⟩
        rcases hR.1 j with hz | ⟨i₂, hs2, hz2⟩
        · exact hz i
        · by_cases h2 : i = i₂
          · subst h2; exact False.elim (hno2 j₀ j i₀ i hi.symm hs1 hz1 hs2 hz2)
          · exact hz2 i h2
  rcases hrow with ⟨i₀, hzero⟩
  have hval : R i₀ i₀ = -1 ∨ R i₀ i₀ = 0 ∨ R i₀ i₀ = 1 := by
    rcases hR.1 i₀ with hz | ⟨i₁, hs, hz⟩
    · exact Or.inr (Or.inl (hz i₀))
    · by_cases h : i₀ = i₁
      · subst h; exact hs.elim (fun h1 => Or.inr (Or.inr h1)) Or.inl
      · exact Or.inr (Or.inl (hz i₀ h))
  have htr : R.trace = R i₀ i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hi => hzero i hi i) (fun h => absurd (Finset.mem_univ _) h)
  have htru : (absMat3 R).trace = |R i₀ i₀| :=
    Finset.sum_eq_single i₀ (fun i _ hi => by simp [absMat3, hzero i hi i])
      (fun h => absurd (Finset.mem_univ _) h)
  have hcol : ∀ j : Fin 3, M.mulVec (a2Root j) = R i₀ j • a2Root i₀ := fun j => by
    rw [hR.2 j, Finset.sum_eq_single i₀ (fun i _ hi => by rw [hzero i hi j, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have hdet1 : (1 - M).det = 1 - R i₀ i₀ := by
    have c00 := congrFun (hcol 0) 0; have c01 := congrFun (hcol 0) 1
    have c20 := congrFun (hcol 2) 0; have c21 := congrFun (hcol 2) 1
    have c10 := congrFun (hcol 1) 0; have c11 := congrFun (hcol 1) 1
    simp only [a2Root, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      at c00 c01 c20 c21 c10 c11
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by omega, show (1 : Fin 2) ≠ 0 by omega, zero_sub]
    rw [c00, c01, c20, c21]
    have h0' := c10; have h1' := c11
    fin_cases i₀ <;> (dsimp [a2Root] at c00 c01 c20 c21 h0' h1' ⊢; linarith)
  have hsq : R i₀ i₀ = 0 → absMat3 R * absMat3 R = 0 := fun h0 => by
    ext i j; simp only [Matrix.mul_apply, absMat3, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i₀
    · rw [hk]; by_cases hi : i = i₀
      · rw [hi, h0]; simp
      · rw [hzero i hi i₀]; simp
    · rw [hzero k hk j]; simp
  exact ⟨i₀, hzero, hval, htr, htru, hdet1, hsq⟩

/-- Recursive left matrix-word product `F (w (k - 1)) * ⋯ * F (w 0)` and its sum over all words. -/
private def matWordProd {n α : Type*} [Fintype n] [DecidableEq n] (F : α → Matrix n n ℤ)
    (w : ℕ → α) : ℕ → Matrix n n ℤ
  | 0 => 1
  | k + 1 => F (w k) * matWordProd F w k

private lemma sum_matWordProd {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (F : α → Matrix n n ℤ) (e : ℕ) (he : 0 < e) :
    (∑ w : Fin e → α, matWordProd F (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) e) =
      (∑ a : α, F a) ^ e := by
  by_cases hne : Nonempty α
  · rcases hne with ⟨a₀⟩
    have aux : ∀ k : ℕ, (∑ w : Fin k → α, matWordProd F
        (fun t => if h : t < k then w ⟨t, h⟩ else a₀) k) = (∑ a : α, F a) ^ k := fun k => by
      induction k with
      | zero => simp [matWordProd]
      | succ k ih =>
        let eqv : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
          { toFun := fun p => Fin.lastCases p.1 p.2
            invFun := fun w => (w (Fin.last k), fun i => w i.castSucc)
            left_inv := fun ⟨_, _⟩ => by simp
            right_inv := fun w => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
        have hprf : ∀ (a : α) (u : Fin k → α) (d : ℕ), d ≤ k →
            matWordProd F (fun t => if h : t < k + 1 then eqv (a, u) ⟨t, h⟩ else a₀) d =
            matWordProd F (fun t => if h : t < k then u ⟨t, h⟩ else a₀) d := by
          intro a u d; induction d with
          | zero => intro _; rfl
          | succ d ihd =>
            intro hd; simp only [matWordProd, ihd (by omega), show d < k + 1 by omega,
              show d < k by omega, ↓reduceDIte]
            have heq_f : eqv (a, u) ⟨d, by omega⟩ = u ⟨d, by omega⟩ :=
              @Fin.lastCases_castSucc k (fun _ => α) a u ⟨d, by omega⟩
            rw [heq_f]
        rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
        have hstep : ∀ (a : α) (u : Fin k → α),
            matWordProd F (fun t => if h : t < k + 1 then eqv (a, u) ⟨t, h⟩ else a₀) (k + 1) =
            F a * matWordProd F (fun t => if h : t < k then u ⟨t, h⟩ else a₀) k := fun a u => by
          simp only [matWordProd, Nat.lt_succ_self, ↓reduceDIte, hprf a u k le_rfl]
          congr 2; change eqv (a, u) (Fin.last k) = a; simp [eqv]
        simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, ih, pow_succ']
    rw [← aux e]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprf : ∀ d ≤ e, matWordProd F (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) d =
        matWordProd F (fun t => if h : t < e then w ⟨t, h⟩ else a₀) d := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd; simp only [matWordProd, ih (by omega), show d < e by omega, ↓reduceDIte,
          Nat.mod_eq_of_lt (show d < e by omega)]
    exact hprf e le_rfl
  · have he1 : IsEmpty α := not_nonempty_iff.mp hne
    have he2 : IsEmpty (Fin e → α) := ⟨fun w => hne ⟨w ⟨0, he⟩⟩⟩
    let _ := he1; let _ := he2; rw [Fintype.sum_empty, Fintype.sum_empty, zero_pow he.ne']

/-- Bijection between subsets `S ⊆ Fin e × Fin k` (via complements) and bitmask words
`Fin e → Fin (2 ^ k)`. -/
private noncomputable def compMaskEquiv (e k : ℕ) :
    Finset (Fin e × Fin k) ≃ (Fin e → Fin (2 ^ k)) where
  toFun S i := ⟨∑ l : Fin k, if (i, l) ∉ S then 2 ^ l.1 else 0, by
    have hbd : ∀ (d : ℕ) (f : Fin d → Prop) [DecidablePred f],
        (∑ l : Fin d, if f l then 2 ^ l.1 else 0) < 2 ^ d := by
      intro d; induction d with
      | zero => intro _ _; simp
      | succ d ih =>
        intro f _; rw [Fin.sum_univ_castSucc]
        have := ih (fun l => f l.castSucc)
        by_cases hfl : f (Fin.last d) <;> simp [hfl, pow_succ] <;> omega
    exact hbd k fun l => (i, l) ∉ S⟩
  invFun w := Finset.univ.filter fun u => ¬ (w u.1).1.testBit u.2.1
  left_inv S := by
    have htb : ∀ (d : ℕ) (f : Fin d → Prop) [DecidablePred f] (j : Fin d),
        (∑ l : Fin d, if f l then 2 ^ l.1 else 0).testBit j.1 = true ↔ f j := by
      intro d; induction d with
      | zero => intro _ _ j; exact Fin.elim0 j
      | succ d ih =>
        intro f _ j; rw [Fin.sum_univ_castSucc]
        have hlo : ∀ (m : ℕ) (g : Fin m → Prop) [DecidablePred g],
            (∑ l : Fin m, if g l then 2 ^ l.1 else 0) < 2 ^ m := by
          intro m; induction m with
          | zero => intro _ _; simp
          | succ m ihm =>
            intro g _; rw [Fin.sum_univ_castSucc]
            have := ihm (fun l => g l.castSucc)
            by_cases hg : g (Fin.last m) <;> simp [hg, pow_succ] <;> omega
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · by_cases hfl : f (Fin.last d)
          · simp only [hfl, ↓reduceIte, Fin.val_last, Fin.val_castSucc, add_comm _ (2 ^ d)]
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (hlo d fun l => f l.castSucc)]
            simp
          · simp only [hfl, ↓reduceIte, add_zero, Fin.val_last, Fin.val_castSucc, iff_false]
            rw [Nat.testBit_lt_two_pow (hlo d fun l => f l.castSucc)]; simp
        · by_cases hfl : f (Fin.last d)
          · simp only [hfl, ↓reduceIte, Fin.val_last, Fin.val_castSucc, add_comm _ (2 ^ d)]
            rw [Nat.testBit_two_pow_add_gt j₀.2]; exact ih (fun l => f l.castSucc) j₀
          · simp only [hfl, ↓reduceIte, add_zero, Fin.val_castSucc]
            exact ih (fun l => f l.castSucc) j₀
    ext ⟨i, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htb k (fun j => (i, j) ∉ S) l,
      not_not]
  right_inv w := by
    have hrec : ∀ (d m : ℕ), m < 2 ^ d →
        (∑ l : Fin d, if m.testBit l.1 = true then 2 ^ l.1 else 0) = m := by
      intro d; induction d with
      | zero => intro m hm; simp at hm; simp [hm]
      | succ d ih =>
        intro m hm; rw [Fin.sum_univ_castSucc]
        by_cases hhi : m < 2 ^ d
        · have hf : m.testBit d = false := Nat.testBit_lt_two_pow hhi
          simp only [Fin.val_last, hf, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_castSucc]
          exact ih m hhi
        · let m' := m - 2 ^ d
          have hm_eq : m = 2 ^ d + m' := by omega
          have hm'_lt : m' < 2 ^ d := by rw [pow_succ] at hm; omega
          rw [hm_eq, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm'_lt]
          simp only [Bool.not_false, ↓reduceIte, Fin.val_castSucc]
          have hcongr : (∑ x : Fin d, if (2 ^ d + m').testBit x.1 = true then 2 ^ x.1 else 0) =
              ∑ x : Fin d, if m'.testBit x.1 = true then 2 ^ x.1 else 0 :=
            Finset.sum_congr rfl fun x _ => by rw [Nat.testBit_two_pow_add_gt x.2]
          rw [hcongr, ih m' hm'_lt, add_comm]
    ext i; dsimp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact hrec k (w i).1 (w i).2

private lemma compMaskEquiv_testBit {e k : ℕ} (S : Finset (Fin e × Fin k)) (i : Fin e) :
    compSlice S i = Nat.testBit (compMaskEquiv e k S i).1 := by
  funext l
  by_cases hl : l < k
  · have hmem : (i, (⟨l, hl⟩ : Fin k)) ∈ (compMaskEquiv e k).symm (compMaskEquiv e k S) ↔
        (i, ⟨l, hl⟩) ∈ S := by rw [(compMaskEquiv e k).symm_apply_apply]
    simp only [compMaskEquiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    simp only [compSlice, hl, ↓reduceDIte]
    set mv : Fin (2 ^ k) := compMaskEquiv e k S i
    change (¬ mv.1.testBit l = true) ↔ _ at hmem
    cases htb : mv.1.testBit l
    · exact if_neg (not_not.mpr (hmem.mp (by rw [htb]; simp)))
    · exact if_pos fun hin => (hmem.mpr hin) htb
  · simp only [compSlice, hl, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (compMaskEquiv e k S i).2
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Complete classification and exact `4`-value Cartan determinant spectrum at height `h = 2`
(Loewy length `L = 3`) for all `e ≥ 1`. -/
lemma tube_heightTwo_classify_and_spectrum {e : ℕ} (he : 0 < e) :
    (∀ S : Finset (Fin e × Fin 2),
      (1 - tubeTransfer e 2 he S).det = 1 ↔ CoParetoAcyclic e 2 he S) ∧
    (let cnt : ℤ → ℤ := fun d => ((Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
        (1 - tubeTransfer e 2 he S).det = d).card : ℤ);
      cnt 1 = loewyThreeBasicNCRCount e ∧
      2 * cnt 0 = (loewyThreeUnsignedTransfer ^ e).trace +
        (loewyThreeSignedTransfer ^ e).trace - (if 3 ∣ e then 4 else 0) ∧
      2 * cnt 2 = (loewyThreeUnsignedTransfer ^ e).trace -
        (loewyThreeSignedTransfer ^ e).trace ∧
      cnt 3 = (if 3 ∣ e then 0 else 1) ∧
      (∀ d : ℤ, d ≠ 0 → d ≠ 1 → d ≠ 2 → d ≠ 3 → cnt d = 0)) := by
  classical
  have hg2 : ∀ m : Fin 4, sliceTransfer 2 (Nat.testBit m.1) = g2Mat m := fun m => by
    fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sliceTransfer, runStart, g2Mat, Nat.testBit]
  let Pword : (Fin e → Fin 4) → Matrix (Fin 2) (Fin 2) ℤ := fun w =>
    matWordProd g2Mat (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) e
  let Rword : (Fin e → Fin 4) → Matrix (Fin 3) (Fin 3) ℤ := fun w =>
    matWordProd r2Mat (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) e
  let Aword : (Fin e → Fin 4) → Matrix (Fin 3) (Fin 3) ℤ := fun w =>
    matWordProd (fun m => absMat3 (r2Mat m)) (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) e
  have hP_eq : ∀ S : Finset (Fin e × Fin 2),
      tubeTransfer e 2 he S = Pword (compMaskEquiv e 2 S) := fun S => by
    have step : ∀ d : ℕ,
        transferPrefix 2 (fun t => compSlice S ⟨t % e, Nat.mod_lt _ he⟩) d =
          matWordProd g2Mat (fun t => compMaskEquiv e 2 S ⟨t % e, Nat.mod_lt _ he⟩) d := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [transferPrefix, ih, compMaskEquiv_testBit, hg2]; rfl
    exact step e
  have hrep : ∀ (ws : ℕ → Fin 4) (d : ℕ),
      IsA2Rep (matWordProd g2Mat ws d) (matWordProd r2Mat ws d) ∧
        absMat3 (matWordProd r2Mat ws d) = matWordProd (fun m => absMat3 (r2Mat m)) ws d := by
    intro ws d; induction d with
    | zero => exact ⟨isA2Rep_one, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matWordProd, absMat3]⟩
    | succ d ih =>
      rcases isA2Rep_mul (g2_isA2Rep (ws d)) ih.1 with ⟨hr, ha⟩
      exact ⟨hr, ha.trans (by rw [ih.2]; rfl)⟩
  -- Exact powers of `(g2Mat 3, r2Mat 3)` mod `3` (the all-`3` word `w3`, corresponding to `S = ∅`).
  let w3 : Fin e → Fin 4 := fun _ => 3
  have hpow3 : ∀ d : ℕ,
      (d % 3 = 0 → g2Mat 3 ^ d = 1 ∧ r2Mat 3 ^ d = 1) ∧
      (d % 3 = 1 → g2Mat 3 ^ d = g2Mat 3 ∧ r2Mat 3 ^ d = r2Mat 3) ∧
      (d % 3 = 2 → g2Mat 3 ^ d = !![0, -1; 1, -1] ∧
        r2Mat 3 ^ d = !![0, -1, 0; 0, 0, -1; 1, 0, 0]) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rcases ih with ⟨h0, h1, h2⟩
      have hrem : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hrem with hr | hr | hr
      · rcases h0 hr with ⟨hg, hrr⟩
        have hm : (d + 1) % 3 = 1 := by omega
        simp [hm, pow_succ', hg, hrr]
      · rcases h1 hr with ⟨hg, hrr⟩
        have hm : (d + 1) % 3 = 2 := by omega
        refine ⟨by omega, by omega, fun _ => ⟨?_, ?_⟩⟩
        · rw [pow_succ', hg]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [g2Mat, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [pow_succ', hrr]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [r2Mat, Matrix.mul_apply, Fin.sum_univ_three]
      · rcases h2 hr with ⟨hg, hrr⟩
        have hm : (d + 1) % 3 = 0 := by omega
        refine ⟨fun _ => ⟨?_, ?_⟩, by omega, by omega⟩
        · rw [pow_succ', hg]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [g2Mat, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [pow_succ', hrr]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [r2Mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hw3_val : Pword w3 = g2Mat 3 ^ e ∧ Rword w3 = r2Mat 3 ^ e := by
    have aux : ∀ d, matWordProd g2Mat (fun _ => (3 : Fin 4)) d = g2Mat 3 ^ d ∧
        matWordProd r2Mat (fun _ => (3 : Fin 4)) d = r2Mat 3 ^ d := by
      intro d; induction d with
      | zero => simp [matWordProd]
      | succ d ih => simp [matWordProd, ih.1, ih.2, pow_succ']
    exact aux e
  have hw3_spec : (1 - Pword w3).det = (if 3 ∣ e then 0 else 3) ∧
      (Rword w3).trace = (if 3 ∣ e then 3 else 0) ∧
      (Aword w3).trace = (if 3 ∣ e then 3 else 0) := by
    have hA3 : Aword w3 = absMat3 (Rword w3) := (hrep _ e).2.symm
    rw [hA3, show Pword w3 = g2Mat 3 ^ e from hw3_val.1,
      show Rword w3 = r2Mat 3 ^ e from hw3_val.2]
    rcases hpow3 e with ⟨h0, h1, h2⟩
    by_cases h3 : 3 ∣ e
    · rcases h0 (Nat.dvd_iff_mod_eq_zero.mp h3) with ⟨hg, hrr⟩
      simp [h3, hg, hrr, Matrix.trace, absMat3]
    · have hrem : e % 3 = 1 ∨ e % 3 = 2 := by omega
      rcases hrem with hr | hr
      · rcases h1 hr with ⟨hg, hrr⟩
        rw [hg, hrr, if_neg h3, if_neg h3]
        simp [g2Mat, r2Mat, Matrix.det_fin_two, Matrix.trace, absMat3, Fin.sum_univ_three]
      · rcases h2 hr with ⟨hg, hrr⟩
        rw [hg, hrr, if_neg h3, if_neg h3]
        simp [Matrix.det_fin_two, Matrix.trace, absMat3, Fin.sum_univ_three]
  have hne_det0 : ∀ w : Fin e → Fin 4, w ≠ w3 → (Pword w).det = 0 := fun w hne => by
    have hex : ∃ i : Fin e, w i ≠ 3 := by
      by_contra hall; exact hne (funext fun i => by by_contra h; exact hall ⟨i, h⟩)
    rcases hex with ⟨i₀, hi₀⟩
    have hgi : (g2Mat (w i₀)).det = 0 := by
      generalize hk : w i₀ = m at hi₀ ⊢
      fin_cases m <;> simp_all [g2Mat, Matrix.det_fin_two]
    have aux : ∀ d, i₀.1 < d → d ≤ e →
        (matWordProd g2Mat (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) d).det = 0 := by
      intro d; induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro h1 h2; simp only [matWordProd, Matrix.det_mul]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h1) with heq | hlt
        · have : (⟨d % e, Nat.mod_lt _ he⟩ : Fin e) = i₀ :=
            Fin.ext (by dsimp only; rw [← heq, Nat.mod_eq_of_lt i₀.2])
          rw [this, hgi, zero_mul]
        · rw [ih hlt (by omega), mul_zero]
    exact aux e i₀.2 le_rfl
  -- Part 1: Greatness `(1 - P).det = 1 ↔ CoParetoAcyclic e 2 he S`.
  have hgreat : ∀ S : Finset (Fin e × Fin 2),
      (1 - tubeTransfer e 2 he S).det = 1 ↔ CoParetoAcyclic e 2 he S := fun S => by
    refine ⟨fun hdet => ?_, coParetoAcyclic_det_eq_one he (by omega)⟩
    let w := compMaskEquiv e 2 S
    rw [hP_eq S] at hdet
    have hnw3 : w ≠ w3 := fun heq => by
      change (1 - Pword w).det = 1 at hdet
      rw [heq, hw3_spec.1] at hdet; by_cases h3 : 3 ∣ e <;> simp [h3] at hdet
    rcases isA2Rep_det_zero (hrep _ e).1 (hne_det0 w hnw3) with
      ⟨i₀, _, _, _, _, hdet1, hsq⟩
    have hA2 : Aword w * Aword w = 0 := by
      have hAw : Aword w = absMat3 (Rword w) := (hrep _ e).2.symm
      have hd0 : Rword w i₀ i₀ = 0 := by
        have h1 : 1 - Rword w i₀ i₀ = 1 := hdet1.symm.trans hdet; linarith
      rw [hAw]; exact hsq hd0
    -- Nonnegativity and walk transition of `A_t := absMat3 (r2Mat (w (t % e)))`.
    let At : ℕ → Matrix (Fin 3) (Fin 3) ℤ :=
      fun t => absMat3 (r2Mat (w ⟨t % e, Nat.mod_lt _ he⟩))
    have hAt_nn : ∀ t i j, 0 ≤ At t i j := fun t i j => abs_nonneg _
    let wprod : ℕ → ℕ → Matrix (Fin 3) (Fin 3) ℤ := fun k d =>
      matWordProd At (fun s => k + s) d
    have hwprod_nn : ∀ k d i j, 0 ≤ wprod k d i j := by
      intro k d; induction d with
      | zero => intro i j; simp [wprod, matWordProd, Matrix.one_apply]; split_ifs <;> omega
      | succ d ih =>
        intro i j; change 0 ≤ (At (k + d) * wprod k d) i j; rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun s _ => mul_nonneg (hAt_nn _ _ _) (ih s j)
    have hwprod_add : ∀ k d₁ d₂, wprod k (d₁ + d₂) = wprod (k + d₁) d₂ * wprod k d₁ := by
      intro k d₁ d₂; induction d₂ with
      | zero => simp [wprod, matWordProd]
      | succ d₂ ih =>
        change At (k + (d₁ + d₂)) * wprod k (d₁ + d₂) =
          (At (k + d₁ + d₂) * wprod (k + d₁) d₂) * wprod k d₁
        rw [ih, ← mul_assoc, add_assoc]
    have hmul_pos : ∀ {X Y : Matrix (Fin 3) (Fin 3) ℤ} (i s j : Fin 3),
        (∀ a b, 0 ≤ X a b) → (∀ a b, 0 ≤ Y a b) → 1 ≤ X i s → 1 ≤ Y s j →
        1 ≤ (X * Y) i j := fun {X Y} i s j hX hY h1 h2 => by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hrest : 0 ≤ ∑ t ∈ Finset.univ.erase s, X i t * Y t j :=
        Finset.sum_nonneg fun t _ => mul_nonneg (hX i t) (hY t j)
      nlinarith
    let st : Fin 2 → Fin 3 := fun l => if l.1 = 0 then 0 else 2
    have hbit : ∀ (t : ℕ) (l : Fin 2),
        ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), l) ∉ S ↔
          (w ⟨t % e, Nat.mod_lt _ he⟩).1.testBit l.1 = true := fun t l => by
      have hc := congrFun (compMaskEquiv_testBit S ⟨t % e, Nat.mod_lt _ he⟩) l.1
      simp only [compSlice, l.2, ↓reduceDIte] at hc; rw [← hc]; simp
    have hedge_walk : ∀ (u v : Fin e × Fin 2), coParetoEdge e 2 he S u v →
        ∀ k : ℕ, k % e = u.1.1 →
          ∃ d : ℕ, 1 ≤ d ∧ (k + u.2.1 + d) % e = (v.1.1 + v.2.1) % e ∧
            1 ≤ wprod (k + u.2.1) d (st v.2) (st u.2) := by
      rintro ⟨iu, lu⟩ ⟨iv, lv⟩ ⟨hu, hv, a, b, ha1, ha2, hb1, hb2, hrect, hR, hL, hveq⟩ k hk
      have hmod_add : ∀ c, (k + c) % e = (iu.1 + c) % e := fun c => by
        dsimp only at hk; rw [Nat.add_mod, hk, Nat.add_mod_mod]
      have hwk : ∀ m : Fin 4, m.1.testBit 0 = true → m.1.testBit 1 = false → m = 1 :=
        fun m h0 h1 => by
        fin_cases m <;> (dsimp [Nat.testBit] at h0 h1; first | rfl | contradiction)
      have hwk3 : ∀ m : Fin 4, m.1.testBit 0 = true → m.1.testBit 1 = true → m = 3 :=
        fun m h0 h1 => by
        fin_cases m <;> (dsimp [Nat.testBit] at h0 h1; first | rfl | contradiction)
      have hwk2 : ∀ m : Fin 4, m.1.testBit 0 = false → m.1.testBit 1 = true → m = 2 :=
        fun m h0 h1 => by
        fin_cases m <;> (dsimp [Nat.testBit] at h0 h1; first | rfl | contradiction)
      have hlu : lu = 0 ∨ lu = 1 := by fin_cases lu <;> simp
      rcases hlu with rfl | rfl
      · have hb : b = 1 := by dsimp at hb2; omega
        have ha : a = 1 ∨ a = 2 := by dsimp at ha2; omega
        subst hb; rcases ha with rfl | rfl
        · -- `(iu, 0) → (iu + 1, 0)` (`a = 1, b = 1`, `w k = 1`):
          dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
          split_ifs at hveq; any_goals (exfalso; omega)
          rcases Prod.mk.inj hveq with ⟨rfl, rfl⟩
          rcases hR with ⟨b', hb', hcv⟩
          have hb0 : b' = 0 := by omega
          subst hb0
          have hm1 : (iu, (1 : Fin 2)) ∈ S := by
            rcases hcv with ⟨h1, _⟩ | h1 | ⟨_, _, hm⟩
            · dsimp at h1; omega
            · dsimp at h1; omega
            · simpa [Nat.mod_eq_of_lt iu.2] using hm
          have hwm : w ⟨k % e, Nat.mod_lt _ he⟩ = 1 := hwk _
            ((hbit k 0).mp (by simpa [hk] using hu))
            (Bool.eq_false_iff.mpr fun ht => ((hbit k 1).mpr ht) (by simpa [hk] using hm1))
          refine ⟨1, le_rfl, by
            change (k + 0 + 1) % e = ((iu.1 + 1) % e + 0) % e
            rw [add_zero, add_zero, Nat.mod_mod, hmod_add 1], ?_⟩
          have hAt0 : At k = absMat3 (r2Mat 1) := by dsimp [At]; rw [hwm]
          simp [wprod, matWordProd, hAt0, r2Mat, absMat3, st]
        · -- `(iu, 0) → (iu + 1, 1)` (`a = 2, b = 1`, `w k = 3`, `w (k + 1) ∈ {2, 3}`):
          dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
          split_ifs at hveq; any_goals (exfalso; omega)
          rcases Prod.mk.inj hveq with ⟨rfl, rfl⟩
          have hnm1 : (iu, (1 : Fin 2)) ∉ S := fun hm =>
            hrect 1 (by omega) 0 (by omega)
              (Or.inr (Or.inr ⟨by dsimp; omega, Nat.zero_le _,
                by simpa [Nat.mod_eq_of_lt iu.2] using hm⟩))
          have hwm0 : w ⟨k % e, Nat.mod_lt _ he⟩ = 3 := hwk3 _
            ((hbit k 0).mp (by simpa [hk] using hu))
            ((hbit k 1).mp (by simpa [hk] using hnm1))
          have hwm1 : (w ⟨(k + 1) % e, Nat.mod_lt _ he⟩).1.testBit 1 = true :=
            (hbit (k + 1) 1).mp (by simpa [hmod_add 1] using hv)
          refine ⟨2, by omega, by
            change (k + 0 + 2) % e = ((iu.1 + 1) % e + 1) % e
            rw [Nat.mod_add_mod, add_zero, hmod_add 2, add_assoc], ?_⟩
          have hA1 : 1 ≤ At (k + 1) 2 1 := by
            dsimp only [At]
            let m1 : Fin 4 := w ⟨(k + 1) % e, Nat.mod_lt _ he⟩
            change m1.1.testBit 1 = true at hwm1; change 1 ≤ absMat3 (r2Mat m1) 2 1
            have : ∀ x : Fin 4, x.1.testBit 1 = true → 1 ≤ absMat3 (r2Mat x) 2 1 := by
              intro x hx; fin_cases x <;> simp [Nat.testBit, r2Mat, absMat3] at hx ⊢
            exact this m1 hwm1
          have hA0 : 1 ≤ wprod (k + 0) 1 1 0 := by
            have hAt0 : At k = absMat3 (r2Mat 3) := by dsimp [At]; rw [hwm0]
            simp [wprod, matWordProd, hAt0, r2Mat, absMat3]
          exact hmul_pos 2 1 0 (hAt_nn _) (hwprod_nn (k + 0) 1) hA1 hA0
      · have ha : a = 1 := by dsimp at ha2; omega
        have hb : b = 1 ∨ b = 2 := by dsimp at hb2; omega
        subst ha; rcases hb with rfl | rfl
        · -- `(iu, 1) → (iu + 1, 1)` (`a = 1, b = 1`, `w (k + 1) = 2`):
          dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
          split_ifs at hveq; any_goals (exfalso; omega)
          rcases Prod.mk.inj hveq with ⟨rfl, rfl⟩
          rcases hL with ⟨a', ha', hcv⟩
          have ha0 : a' = 0 := by omega
          subst ha0
          have hm0 : ((⟨(k + 1) % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 2)) ∈ S := by
            rcases hcv with ⟨h1, _⟩ | h1 | ⟨_, _, hm⟩
            · dsimp at h1; omega
            · dsimp at h1; omega
            · simpa [hmod_add 1] using hm
          have hwm1 : w ⟨(k + 1) % e, Nat.mod_lt _ he⟩ = 2 := hwk2 _
            (Bool.eq_false_iff.mpr fun ht => ((hbit (k + 1) 0).mpr ht) hm0)
            ((hbit (k + 1) 1).mp (by simpa [hmod_add 1] using hv))
          refine ⟨1, le_rfl, by
            change (k + 1 + 1) % e = ((iu.1 + 1) % e + 1) % e
            rw [Nat.mod_add_mod, add_assoc, hmod_add 2, add_assoc], ?_⟩
          have hAt1 : At (k + 1) = absMat3 (r2Mat 2) := by dsimp [At]; rw [hwm1]
          simp [wprod, matWordProd, add_zero, hAt1, r2Mat, absMat3, st]
        · -- `(iu, 1) → (iu + 2, 0)` (`a = 1, b = 2`, `w (k + 1) ∈ {1, 3}`):
          dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
          split_ifs at hveq; any_goals (exfalso; omega)
          rcases Prod.mk.inj hveq with ⟨rfl, rfl⟩
          have hnm0 : ((⟨(k + 1) % e, Nat.mod_lt _ he⟩ : Fin e), (0 : Fin 2)) ∉ S := fun hm =>
            hrect 0 (by omega) 1 (by omega)
              (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by simpa [hmod_add 1] using hm⟩))
          have hwm1 : (w ⟨(k + 1) % e, Nat.mod_lt _ he⟩).1.testBit 0 = true :=
            (hbit (k + 1) 0).mp hnm0
          refine ⟨1, le_rfl, by
            change (k + 1 + 1) % e = ((iu.1 + 1 + 1) % e + 0) % e
            rw [add_zero, Nat.mod_mod, add_assoc, hmod_add 2, add_assoc], ?_⟩
          have hAt1 : At (k + 1) = absMat3 (r2Mat (w ⟨(k + 1) % e, Nat.mod_lt _ he⟩)) := rfl
          simp only [wprod, matWordProd, Matrix.mul_one, Fin.val_one, add_zero, hAt1, st,
            one_ne_zero, ↓reduceIte]
          let m1 : Fin 4 := w ⟨(k + 1) % e, Nat.mod_lt _ he⟩
          change m1.1.testBit 0 = true at hwm1; change 1 ≤ absMat3 (r2Mat m1) 0 2
          have : ∀ x : Fin 4, x.1.testBit 0 = true → 1 ≤ absMat3 (r2Mat x) 0 2 := by
            intro x hx; fin_cases x <;> simp [Nat.testBit, r2Mat, absMat3] at hx ⊢
          exact this m1 hwm1
    -- Shift `u_0` to time `0`? Even simpler: periodicity `wprod 0 (q * e) = (Aword w)^q`,
    -- and along the cycle starting at `t₀ = u₀.1.1 + u₀.2.1`, wrap around to a multiple of `e`.
    rintro ⟨p, hp, cyc, hcyc⟩
    have hchain : ∀ n : ℕ, ∃ d : ℕ, n ≤ d ∧
        ((cyc ⟨0, hp⟩).1.1 + (cyc ⟨0, hp⟩).2.1 + d) % e =
          ((cyc ⟨n % p, Nat.mod_lt _ hp⟩).1.1 + (cyc ⟨n % p, Nat.mod_lt _ hp⟩).2.1) % e ∧
        1 ≤ wprod ((cyc ⟨0, hp⟩).1.1 + (cyc ⟨0, hp⟩).2.1) d
          (st (cyc ⟨n % p, Nat.mod_lt _ hp⟩).2) (st (cyc ⟨0, hp⟩).2) := by
      intro n; induction n with
      | zero => exact ⟨0, le_rfl, rfl, by simp [wprod, matWordProd]⟩
      | succ n ih =>
        rcases ih with ⟨d, hnd, hmd, hpos⟩
        let tn : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩
        let k₀ := (cyc ⟨0, hp⟩).1.1 + (cyc ⟨0, hp⟩).2.1
        have hstep := hcyc tn
        -- Lift `k₀ + d = k' + (cyc tn).2.1` (add `e` so `k₀ + d + e ≥ (cyc tn).2.1`):
        have hper_w : ∀ a b, wprod (a + e) b = wprod a b := by
          intro a b; induction b with
          | zero => rfl
          | succ b ihb =>
            simp only [wprod, matWordProd, ihb]
            have hfe : (⟨(a + e + b) % e, Nat.mod_lt _ he⟩ : Fin e) =
                ⟨(a + b) % e, Nat.mod_lt _ he⟩ :=
              Fin.ext (by dsimp; rw [show a + e + b = a + b + e by omega, Nat.add_mod_right])
            exact congrArg (· * wprod a b) (congrArg (fun x => absMat3 (r2Mat (w x))) hfe)
        let k' := k₀ + d + e - (cyc tn).2.1
        have hk'_eq : k' + (cyc tn).2.1 = k₀ + d + e := by
          have := (cyc tn).2.2; have := he; omega
        have hk'_mod : k' % e = (cyc tn).1.1 := by
          have h1 : (k' + (cyc tn).2.1) % e = ((cyc tn).1.1 + (cyc tn).2.1) % e := by
            rw [hk'_eq, Nat.add_mod_right]; exact hmd
          have h2 : (k' % e + e - (cyc tn).1.1) % e = 0 := by
            have := congrArg (fun x => (x + (e - (cyc tn).2.1 % e)) % e) h1
            have hlt1 : k' % e < e := Nat.mod_lt _ he
            have hlt2 := (cyc tn).1.2
            have hlt3 : (cyc tn).2.1 % e < e := Nat.mod_lt _ he
            have hA : (k' + (cyc tn).2.1) % e = (k' % e + (cyc tn).2.1 % e) % e :=
              Nat.add_mod _ _ _
            have hB : ((cyc tn).1.1 + (cyc tn).2.1) % e =
                ((cyc tn).1.1 + (cyc tn).2.1 % e) % e := (Nat.add_mod_mod _ _ _).symm
            rw [hA, Nat.mod_add_mod, show k' % e + (cyc tn).2.1 % e + (e - (cyc tn).2.1 % e) =
                k' % e + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
              hB, Nat.mod_add_mod, show (cyc tn).1.1 + (cyc tn).2.1 % e +
                (e - (cyc tn).2.1 % e) = (cyc tn).1.1 + e by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at this
            rw [this, show (cyc tn).1.1 + e - (cyc tn).1.1 = e by omega, Nat.mod_self]
          have hlt1 : k' % e < e := Nat.mod_lt _ he
          have hlt2 := (cyc tn).1.2
          by_cases hge : (cyc tn).1.1 ≤ k' % e
          · rw [show k' % e + e - (cyc tn).1.1 = (k' % e - (cyc tn).1.1) + e by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        rcases hedge_walk _ _ hstep k' hk'_mod with ⟨d₂, hd₂, hm₂, hp₂⟩
        rw [hk'_eq, show k₀ + d + e + d₂ = k₀ + d + d₂ + e by omega, Nat.add_mod_right] at hm₂
        rw [hk'_eq, hper_w] at hp₂
        have htn1 : (⟨(tn.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
            ⟨(n + 1) % p, Nat.mod_lt _ hp⟩ := Fin.ext (Nat.mod_add_mod n p 1)
        rw [htn1] at hm₂ hp₂
        refine ⟨d + d₂, by omega, by rwa [← add_assoc], ?_⟩
        rw [hwprod_add k₀ d d₂]
        exact hmul_pos _ _ _ (hwprod_nn _ _) (hwprod_nn _ _) hp₂ hpos
    rcases hchain p with ⟨d, hpd, hmd, hpos⟩
    simp only [Nat.mod_self] at hmd hpos
    let k₀ := (cyc ⟨0, hp⟩).1.1 + (cyc ⟨0, hp⟩).2.1
    let s₀ := st (cyc ⟨0, hp⟩).2
    have hde : d % e = 0 := by
      have h1 : (k₀ % e + d % e) % e = k₀ % e := by rw [← Nat.add_mod]; exact hmd
      have hklt : k₀ % e < e := Nat.mod_lt _ he
      have hdlt : d % e < e := Nat.mod_lt _ he
      by_cases hlt : k₀ % e + d % e < e
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : (k₀ % e + d % e) % e = k₀ % e + d % e - e := by
          conv_lhs => rw [show k₀ % e + d % e = (k₀ % e + d % e - e) + e by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    let q := d / e
    have hd_eq : d = q * e := by
      have hdm := Nat.div_add_mod d e; rw [hde, add_zero, mul_comm] at hdm; exact hdm.symm
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h1
      · rw [h0, zero_mul] at hd_eq; omega
      · exact h1
    -- `wprod k₀ (3 * q * e)` contains `wprod 0 (2 * e) = Aword w * Aword w = 0` inside.
    have h3 : 1 ≤ wprod k₀ (d + (d + d)) s₀ s₀ := by
      rw [hwprod_add k₀ d (d + d), hwprod_add (k₀ + d) d d]
      have hper : ∀ a b, a % e = k₀ % e → wprod a b = wprod k₀ b := by
        intro a b ha; induction b with
        | zero => rfl
        | succ b ihb =>
          simp only [wprod, matWordProd, ihb]
          have hfe : (⟨(a + b) % e, Nat.mod_lt _ he⟩ : Fin e) =
              ⟨(k₀ + b) % e, Nat.mod_lt _ he⟩ :=
            Fin.ext (by dsimp; rw [Nat.add_mod, ha, ← Nat.add_mod])
          exact congrArg (· * wprod k₀ b) (congrArg (fun x => absMat3 (r2Mat (w x))) hfe)
      rw [hper (k₀ + d) d (by rw [hd_eq, Nat.add_mul_mod_self_right]),
        hper (k₀ + d + d) d (by rw [hd_eq, add_assoc, ← two_mul, ← mul_assoc,
          Nat.add_mul_mod_self_right])]
      have hnn2 : ∀ x y, 0 ≤ (wprod k₀ d * wprod k₀ d) x y := fun x y => by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (hwprod_nn _ _ _ _) (hwprod_nn _ _ _ _)
      exact hmul_pos _ _ _ hnn2 (hwprod_nn _ _)
        (hmul_pos _ _ _ (hwprod_nn _ _) (hwprod_nn _ _) hpos hpos) hpos
    have hAe : ∀ m, m % e = 0 → wprod m e = Aword w := fun m hm => by
      have step : ∀ c ≤ e, wprod m c =
          matWordProd (fun x => absMat3 (r2Mat x)) (fun t => w ⟨t % e, Nat.mod_lt _ he⟩) c := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih =>
          intro hc; simp only [wprod, matWordProd, ih (by omega), At]
          have hfe : (⟨(m + c) % e, Nat.mod_lt _ he⟩ : Fin e) =
              ⟨c % e, Nat.mod_lt _ he⟩ :=
            Fin.ext (by dsimp; rw [Nat.add_mod, hm, zero_add, Nat.mod_mod])
          exact congrArg (· * matWordProd (fun x => absMat3 (r2Mat x)) _ c)
            (congrArg (fun x => absMat3 (r2Mat (w x))) hfe)
      exact step e le_rfl
    let r₁ := e - k₀ % e
    have hr1 : r₁ ≤ q * e := by
      have : 1 * e ≤ q * e := Nat.mul_le_mul_right e hq1; omega
    have hsplit : d + (d + d) = r₁ + (e + e) + (3 * (q * e) - r₁ - 2 * e) := by
      have : 1 * e ≤ q * e := Nat.mul_le_mul_right e hq1; omega
    have hm1 : (k₀ + r₁) % e = 0 := by
      have hklt : k₀ % e < e := Nat.mod_lt _ he
      rw [Nat.add_mod]
      by_cases h0 : k₀ % e = 0
      · simp [r₁, h0]
      · rw [Nat.mod_eq_of_lt (show r₁ < e by omega),
          show k₀ % e + r₁ = e by omega, Nat.mod_self]
    have hzero : wprod k₀ (d + (d + d)) = 0 := by
      rw [hsplit, hwprod_add, hwprod_add k₀ r₁ (e + e), hwprod_add (k₀ + r₁) e e,
        hAe (k₀ + r₁) hm1, hAe (k₀ + r₁ + e) (by rw [Nat.add_mod_right]; exact hm1),
        hA2, zero_mul, mul_zero]
    rw [hzero] at h3; simp at h3
  -- Part 2: Exact `4`-value spectrum via `sum_matWordProd` on `Rword` and `Aword`.
  refine ⟨hgreat, ?_⟩
  intro cnt
  have hcnt : ∀ d : ℤ, cnt d =
      ((Finset.univ.filter fun w : Fin e → Fin 4 => (1 - Pword w).det = d).card : ℤ) := fun d => by
    refine congrArg Nat.cast (Finset.card_bij (fun S _ => compMaskEquiv e 2 S)
      (fun S hS => by
        have hd : (1 - tubeTransfer e 2 he S).det = d := (Finset.mem_filter.mp hS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_eq S ▸ hd⟩)
      (fun _ _ _ _ h => (compMaskEquiv e 2).injective h)
      (fun w hw => ⟨(compMaskEquiv e 2).symm w, by
        have hd : (1 - Pword w).det = d := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hP_eq, (compMaskEquiv e 2).apply_symm_apply]; exact hd,
        (compMaskEquiv e 2).apply_symm_apply w⟩))
  have hlaw : ∀ w : Fin e → Fin 4, w ≠ w3 →
      ((1 - Pword w).det = 0 ∧ (Aword w).trace = 1 ∧ (Rword w).trace = 1) ∨
      ((1 - Pword w).det = 1 ∧ (Aword w).trace = 0 ∧ (Rword w).trace = 0) ∨
      ((1 - Pword w).det = 2 ∧ (Aword w).trace = 1 ∧ (Rword w).trace = -1) := fun w hne => by
    rcases isA2Rep_det_zero (hrep _ e).1 (hne_det0 w hne) with
      ⟨i₀, _, hval, htr, htru, hdet1, _⟩
    have hAw : Aword w = absMat3 (Rword w) := (hrep _ e).2.symm
    rw [hAw, htr, htru, hdet1]
    rcases hval with h | h | h
    · exact Or.inr (Or.inr (by simp [h]))
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])
  have hsumQ : (∑ m : Fin 4, absMat3 (r2Mat m)) = loewyThreeUnsignedTransfer := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, r2Mat, absMat3, loewyThreeUnsignedTransfer]
  have hsumQs : (∑ m : Fin 4, r2Mat m) = loewyThreeSignedTransfer := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, r2Mat, loewyThreeSignedTransfer]
  have htrU : (∑ w : Fin e → Fin 4, (Aword w).trace) = (loewyThreeUnsignedTransfer ^ e).trace := by
    rw [← Matrix.trace_sum, sum_matWordProd _ e he, hsumQ]
  have htrS : (∑ w : Fin e → Fin 4, (Rword w).trace) = (loewyThreeSignedTransfer ^ e).trace := by
    rw [← Matrix.trace_sum, sum_matWordProd _ e he, hsumQs]
  let Ff : ℤ → Finset (Fin e → Fin 4) := fun d =>
    Finset.univ.filter fun w => (1 - Pword w).det = d
  have hother : ∀ d : ℤ, d ≠ 0 → d ≠ 1 → d ≠ 2 → d ≠ 3 → cnt d = 0 := by
    intro d h0 h1 h2 h3; rw [hcnt d]; simp only [Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
    intro w; by_cases hw : w = w3
    · rw [hw, hw3_spec.1]; split_ifs <;> omega
    · rcases hlaw w hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hc3 : cnt 3 = if 3 ∣ e then 0 else 1 := by
    rw [hcnt 3]
    by_cases h3 : 3 ∣ e
    · rw [if_pos h3]; simp only [Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
      intro w; by_cases hw : w = w3
      · rw [hw, hw3_spec.1, if_pos h3]; omega
      · rcases hlaw w hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rw [if_neg h3]
      have heq : Ff 3 = {w3} := by
        ext w; simp only [Ff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hw : w = w3
        · simp [hw, hw3_spec.1, h3]
        · simp only [hw, iff_false]; rcases hlaw w hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      change ((Ff 3).card : ℤ) = 1; rw [heq]; simp
  have hptU : ∀ w : Fin e → Fin 4, (Aword w).trace =
      (if (1 - Pword w).det = 0 then 1 else 0) + (if (1 - Pword w).det = 2 then 1 else 0) +
      (if w = w3 ∧ 3 ∣ e then 2 else 0) := fun w => by
    by_cases hw : w = w3
    · subst hw; rw [hw3_spec.1, hw3_spec.2.2]; by_cases h3 : 3 ∣ e <;> simp [h3]
    · rcases hlaw w hw with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [hw, h1, h2]
  have hptS : ∀ w : Fin e → Fin 4, (Rword w).trace =
      (if (1 - Pword w).det = 0 then 1 else 0) - (if (1 - Pword w).det = 2 then 1 else 0) +
      (if w = w3 ∧ 3 ∣ e then 2 else 0) := fun w => by
    by_cases hw : w = w3
    · subst hw; rw [hw3_spec.1, hw3_spec.2.1]; by_cases h3 : 3 ∣ e <;> simp [h3]
    · rcases hlaw w hw with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> simp [hw, h1, h3]
  have hsum_ind : ∀ d : ℤ,
      (∑ w : Fin e → Fin 4, if (1 - Pword w).det = d then (1 : ℤ) else 0) = cnt d := fun d => by
    rw [hcnt d]; simp [Finset.sum_boole]
  have hsum_w3 : (∑ w : Fin e → Fin 4, if w = w3 ∧ 3 ∣ e then (2 : ℤ) else 0) =
      if 3 ∣ e then 2 else 0 := by
    by_cases h3 : 3 ∣ e <;> simp [h3]
  simp_rw [hptU, Finset.sum_add_distrib, hsum_ind, hsum_w3] at htrU
  simp_rw [hptS, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ind, hsum_w3] at htrS
  have htot : cnt 0 + cnt 1 + cnt 2 + cnt 3 = (4 : ℤ) ^ e := by
    have hpt1 : ∀ w : Fin e → Fin 4, (1 : ℤ) =
        (if (1 - Pword w).det = 0 then 1 else 0) + (if (1 - Pword w).det = 1 then 1 else 0) +
        (if (1 - Pword w).det = 2 then 1 else 0) + (if (1 - Pword w).det = 3 then 1 else 0) := by
      intro w; by_cases hw : w = w3
      · rw [hw, hw3_spec.1]; by_cases h3 : 3 ∣ e <;> simp [h3]
      · rcases hlaw w hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hs : (∑ _w : Fin e → Fin 4, (1 : ℤ)) = (4 : ℤ) ^ e := by simp
    conv_lhs at hs => arg 2; ext w; rw [hpt1 w]
    simp only [Finset.sum_add_distrib, hsum_ind] at hs; exact hs
  refine ⟨?_, ?_, ?_, hc3, hother⟩
  · unfold loewyThreeBasicNCRCount; rw [hc3] at htot
    by_cases h3 : 3 ∣ e <;> simp only [h3, ↓reduceIte] at htrU htot ⊢ <;> linarith
  · by_cases h3 : 3 ∣ e <;> simp only [h3, ↓reduceIte] at htrU htrS ⊢ <;> linarith
  · linarith

/-- Explicit `8` slice matrices at height `h = 3` (Loewy length `L = 4`). -/
private def g3Mat : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 0
  | 1 => !![-1, 1, 0; 0, 0, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, -1, 1; 0, 0, 0]
  | 3 => !![-1, 1, 0; -1, 0, 1; 0, 0, 0]
  | 4 => !![0, 0, 0; 0, 0, 0; 0, 0, -1]
  | 5 => !![-1, 1, 0; 0, 0, 0; 0, 0, -1]
  | 6 => !![0, 0, 0; 0, -1, 1; 0, -1, 0]
  | 7 => !![-1, 1, 0; -1, 0, 1; -1, 0, 0]

private lemma sliceTransfer_eq_g3Mat (m : Fin 8) :
    sliceTransfer 3 (Nat.testBit m.1) = g3Mat m := by
  rw [sliceTransfer_three]; fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [g3Mat, Nat.testBit]

/-- Necessary bitmask condition for every directed edge `coParetoEdge e 3 he S u v`. -/
private def edge3Cond {e : ℕ} (he : 0 < e) (w : Fin e → Fin 8)
    (u v : Fin e × Fin 3) : Prop :=
  let B : ℕ → ℕ → Prop := fun t l => (w ⟨t % e, Nat.mod_lt _ he⟩).1.testBit l = true
  let i := u.1.1
  let sh : ℕ → Fin e := fun d => ⟨(i + d) % e, Nat.mod_lt _ he⟩
  (u.2 = 0 ∧ B i 0 ∧ (
    (¬ B i 1 ∧ B (i + 1) 0 ∧ v = (sh 1, 0)) ∨
    (B i 1 ∧ ¬ B i 2 ∧ B (i + 1) 1 ∧ v = (sh 1, 1)) ∨
    (B i 1 ∧ B i 2 ∧ B (i + 1) 2 ∧ v = (sh 1, 2)))) ∨
  (u.2 = 1 ∧ B i 1 ∧ (
    (¬ B i 2 ∧ ¬ B (i + 1) 0 ∧ B (i + 1) 1 ∧ v = (sh 1, 1)) ∨
    (B i 2 ∧ (¬ B (i + 1) 0 ∨ ¬ B (i + 1) 1) ∧ B (i + 1) 2 ∧ v = (sh 1, 2)) ∨
    (B (i + 1) 0 ∧ (¬ B i 2 ∨ ¬ B (i + 1) 1) ∧ B (i + 2) 0 ∧ v = (sh 2, 0)) ∨
    (B i 2 ∧ B (i + 1) 0 ∧ B (i + 1) 1 ∧ B (i + 2) 1 ∧ v = (sh 2, 1)))) ∨
  (u.2 = 2 ∧ B i 2 ∧ (
    (¬ B (i + 1) 1 ∧ B (i + 1) 2 ∧ v = (sh 1, 2)) ∨
    (B (i + 1) 1 ∧ ¬ B (i + 2) 0 ∧ B (i + 2) 1 ∧ v = (sh 2, 1)) ∨
    (B (i + 1) 1 ∧ B (i + 2) 0 ∧ B (i + 3) 0 ∧ v = (sh 3, 0))))

private lemma coParetoEdge_three_imp {e : ℕ} {he : 0 < e} {S : Finset (Fin e × Fin 3)}
    {u v : Fin e × Fin 3} (hed : coParetoEdge e 3 he S u v) :
    edge3Cond he (compMaskEquiv e 3 S) u v := by
  let w := compMaskEquiv e 3 S
  have hB : ∀ (t : ℕ) (l : Fin 3),
      (w ⟨t % e, Nat.mod_lt _ he⟩).1.testBit l.1 = true ↔
        ((⟨t % e, Nat.mod_lt _ he⟩ : Fin e), l) ∉ S := fun t l => by
    have hc := congrFun (compMaskEquiv_testBit S ⟨t % e, Nat.mod_lt _ he⟩) l.1
    simp only [compSlice, l.2, ↓reduceDIte] at hc; rw [← hc]; simp
  rcases u with ⟨i, lu⟩
  rcases hed with ⟨hu, hv, a, b, ha1, ha2, hb1, hb2, hrect, hR, hL, hveq⟩
  have hncov : ∀ a' < a, ∀ b' < b, (hl : lu.1 + a' < 3) → b' ≤ lu.1 →
      (w ⟨(i.1 + b') % e, Nat.mod_lt _ he⟩).1.testBit (lu.1 + a' - b') = true :=
    fun a' ha' b' hb' hl hbl => (hB (i.1 + b') ⟨lu.1 + a' - b', by omega⟩).mpr fun hm =>
      hrect a' ha' b' hb' (Or.inr (Or.inr ⟨hl, hbl, hm⟩))
  have hcov_not : ∀ a' b', tubeCovered e 3 he S (i, lu) a' b' →
      lu.1 + a' < 3 → b' ≤ lu.1 →
      ¬ ((w ⟨(i.1 + b') % e, Nat.mod_lt _ he⟩).1.testBit (lu.1 + a' - b') = true) :=
    fun a' b' hcv h1 h2 ht => by
      rcases hcv with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
      · dsimp at ha; omega
      · dsimp at hb; omega
      · exact ((hB (i.1 + b') ⟨lu.1 + a' - b', by omega⟩).mp ht) hm
  have hiu : (w ⟨i.1 % e, Nat.mod_lt _ he⟩).1.testBit lu.1 = true :=
    (hB i.1 lu).mpr (by simpa [Nat.mod_eq_of_lt i.2] using hu)
  have hlu : lu = 0 ∨ lu = 1 ∨ lu = 2 := by fin_cases lu <;> simp
  rcases hlu with rfl | rfl | rfl
  · refine Or.inl ⟨rfl, hiu, ?_⟩
    have hb : b = 1 := by dsimp at hb2; omega
    have ha : a = 1 ∨ a = 2 ∨ a = 3 := by dsimp at ha2; omega
    subst hb; rcases ha with rfl | rfl | rfl
    · rcases hR with ⟨b', hb', hcv⟩; have : b' = 0 := by omega
      subst this; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inl ⟨by simpa using hcov_not 1 0 hcv (by omega) le_rfl,
        (hB (i.1 + 1) 0).mpr (hveq ▸ hv), hveq⟩
    · rcases hR with ⟨b', hb', hcv⟩; have : b' = 0 := by omega
      subst this; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inr (Or.inl ⟨by simpa using hncov 1 (by omega) 0 (by omega) (by omega) le_rfl,
        by simpa using hcov_not 2 0 hcv (by omega) le_rfl,
        (hB (i.1 + 1) 1).mpr (hveq ▸ hv), hveq⟩)
    · have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inr (Or.inr ⟨by simpa using hncov 1 (by omega) 0 (by omega) (by omega) le_rfl,
        by simpa using hncov 2 (by omega) 0 (by omega) (by omega) le_rfl,
        (hB (i.1 + 1) 2).mpr (hveq ▸ hv), hveq⟩)
  · refine Or.inr (Or.inl ⟨rfl, hiu, ?_⟩)
    have ha : a = 1 ∨ a = 2 := by dsimp at ha2; omega
    have hb : b = 1 ∨ b = 2 := by dsimp at hb2; omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hR with ⟨b', hb', hcvR⟩; rcases hL with ⟨a', ha', hcvL⟩
      have : b' = 0 ∧ a' = 0 := by omega
      rcases this with ⟨rfl, rfl⟩; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inl ⟨by simpa using hcov_not 1 0 hcvR (by omega) (by omega),
        by simpa using hcov_not 0 1 hcvL (by omega) le_rfl,
        (hB (i.1 + 1) 1).mpr (hveq ▸ hv), hveq⟩
    · rcases hR with ⟨b', hb', hcvR⟩
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      on_goal 2 => exfalso; omega
      simp only [add_assoc] at hveq
      have hrb : ¬ ((w ⟨i.1 % e, Nat.mod_lt _ he⟩).1.testBit 2 = true) ∨
          ¬ ((w ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩).1.testBit 1 = true) := by
        have : b' = 0 ∨ b' = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl (by simpa using hcov_not 1 0 hcvR (by omega) (by omega))
        · exact Or.inr (by simpa using hcov_not 1 1 hcvR (by omega) le_rfl)
      exact Or.inr (Or.inr (Or.inl
        ⟨by simpa using hncov 0 (by omega) 1 (by omega) (by omega) le_rfl, hrb,
          (hB (i.1 + 2) 0).mpr (hveq ▸ hv), hveq⟩))
    · rcases hL with ⟨a', ha', hcvL⟩; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      have hlb : ¬ ((w ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩).1.testBit 0 = true) ∨
          ¬ ((w ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩).1.testBit 1 = true) := by
        have : a' = 0 ∨ a' = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl (by simpa using hcov_not 0 1 hcvL (by omega) le_rfl)
        · exact Or.inr (by simpa using hcov_not 1 1 hcvL (by omega) le_rfl)
      exact Or.inr (Or.inl ⟨by simpa using hncov 1 (by omega) 0 (by omega) (by omega) (by omega),
        hlb, (hB (i.1 + 1) 2).mpr (hveq ▸ hv), hveq⟩)
    · dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      on_goal 2 => exfalso; omega
      simp only [add_assoc] at hveq
      exact Or.inr (Or.inr (Or.inr
        ⟨by simpa using hncov 1 (by omega) 0 (by omega) (by omega) (by omega),
          by simpa using hncov 0 (by omega) 1 (by omega) (by omega) le_rfl,
          by simpa using hncov 1 (by omega) 1 (by omega) (by omega) le_rfl,
          (hB (i.1 + 2) 1).mpr (hveq ▸ hv), hveq⟩))
  · refine Or.inr (Or.inr ⟨rfl, hiu, ?_⟩)
    have ha : a = 1 := by dsimp at ha2; omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 := by dsimp at hb2; omega
    subst ha; rcases hb with rfl | rfl | rfl
    · rcases hL with ⟨a', ha', hcv⟩; have : a' = 0 := by omega
      subst this; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inl ⟨by simpa using hcov_not 0 1 hcv (by omega) (by omega),
        (hB (i.1 + 1) 2).mpr (hveq ▸ hv), hveq⟩
    · rcases hL with ⟨a', ha', hcv⟩; have : a' = 0 := by omega
      subst this; have hveq' : v = _ := hveq; clear hveq; rename' hveq' => hveq
      dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      any_goals (exfalso; omega)
      exact Or.inr (Or.inl ⟨by simpa using hncov 0 (by omega) 1 (by omega) (by omega) (by omega),
        by simpa using hcov_not 0 2 hcv (by omega) le_rfl,
        (hB (i.1 + 2) 1).mpr (hveq ▸ hv), hveq⟩)
    · dsimp only [tubeCorner, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hveq
      split_ifs at hveq with hif
      on_goal 2 => exfalso; omega
      simp only [add_assoc] at hveq
      exact Or.inr (Or.inr ⟨by simpa using hncov 0 (by omega) 1 (by omega) (by omega) (by omega),
        by simpa using hncov 0 (by omega) 2 (by omega) (by omega) le_rfl,
        (hB (i.1 + 3) 0).mpr (hveq ▸ hv), hveq⟩)

private lemma cycle_has_upward_or_const {e p : ℕ} (hp : 0 < p) (cyc : Fin p → Fin e × Fin 3) :
    (∃ l₀ : Fin 3, ∀ t : Fin p, (cyc t).2 = l₀) ∨
    (∃ t : Fin p, (cyc t).2.1 < (cyc ⟨(t.1 + 1) % p, Nat.mod_lt _ hp⟩).2.1) := by
  by_cases hup : ∃ t : Fin p, (cyc t).2.1 < (cyc ⟨(t.1 + 1) % p, Nat.mod_lt _ hp⟩).2.1
  · exact Or.inr hup
  · refine Or.inl ⟨(cyc ⟨0, hp⟩).2, fun t => Fin.ext ?_⟩
    have hle : ∀ s : Fin p, (cyc ⟨(s.1 + 1) % p, Nat.mod_lt _ hp⟩).2.1 ≤ (cyc s).2.1 :=
      fun s => Nat.le_of_not_lt fun h => hup ⟨s, h⟩
    have hmon : ∀ a b, a ≤ b →
        (cyc ⟨b % p, Nat.mod_lt _ hp⟩).2.1 ≤ (cyc ⟨a % p, Nat.mod_lt _ hp⟩).2.1 := by
      intro a b; induction b with
      | zero => intro h; rw [Nat.le_zero.mp h]
      | succ b ih =>
        intro h; rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · have hs := hle ⟨b % p, Nat.mod_lt _ hp⟩
          have hbe : (⟨((⟨b % p, Nat.mod_lt _ hp⟩ : Fin p).1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
              ⟨(b + 1) % p, Nat.mod_lt _ hp⟩ := Fin.ext (Nat.mod_add_mod b p 1)
          rw [hbe] at hs; exact hs.trans (ih (by omega))
    have h1 := hmon 0 t.1 (Nat.zero_le _)
    have h2 := hmon t.1 p (le_of_lt t.2)
    have ht1 : (⟨t.1 % p, Nat.mod_lt _ hp⟩ : Fin p) = t := Fin.ext (Nat.mod_eq_of_lt t.2)
    have hp0 : (⟨p % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (Nat.mod_self p)
    have hz0 : (⟨0 % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (Nat.zero_mod p)
    rw [ht1, hz0] at h1; rw [ht1, hp0] at h2; omega

/-- Arithmetic characterization of the three bits of a `Fin 8` mask (for instant `omega`). -/
private lemma fin8_tb (m : Fin 8) :
    (m.1.testBit 0 = true ↔ m.1 % 2 = 1) ∧
    (m.1.testBit 1 = true ↔ m.1 / 2 % 2 = 1) ∧
    (m.1.testBit 2 = true ↔ m.1 / 4 % 2 = 1) := by
  fin_cases m <;> simp [Nat.testBit]

private lemma fin8_eq {m : Fin 8} {k : ℕ} (h : m.1 = k) : m = ⟨k, h ▸ m.2⟩ := Fin.ext h

private def tube23Bad (a b : Fin 8) : Prop :=
  ((a = 1 ∨ a = 5) ∧ (b = 1 ∨ b = 5)) ∨
  ((a = 4 ∨ a = 5) ∧ (b = 4 ∨ b = 5)) ∨
  (a = 2 ∧ b = 2) ∨
  ((a = 3 ∨ a = 6 ∨ a = 7) ∧ (b = 3 ∨ b = 6 ∨ b = 7)) ∨
  (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5)

private lemma tube23_bad_det (a b : Fin 8) (hb : tube23Bad a b) :
    (1 - g3Mat b * g3Mat a).det ≠ 1 ∧ (1 - g3Mat b * g3Mat a).det ≠ -1 := by
  have eval : (1 - g3Mat b * g3Mat a).det = 0 ∨ (1 - g3Mat b * g3Mat a).det = 2 ∨
      (1 - g3Mat b * g3Mat a).det = 3 := by
    rcases hb with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [g3Mat, Matrix.det_fin_three]
  rcases eval with h | h | h <;> omega

/-- Sporadic pair `(e, h) = (2, 3)` (`N_K(2, 4)`): unimodularly great with `45` basic NCRs. -/
private lemma tube23_good_card
    (hbad : ∀ S : Finset (Fin 2 × Fin 3), CoParetoAcyclic 2 3 (by omega) S ↔
      ¬ tube23Bad (compMaskEquiv 2 3 S 0) (compMaskEquiv 2 3 S 1)) :
    (@Finset.filter (Finset (Fin 2 × Fin 3)) (fun S => CoParetoAcyclic 2 3 (by omega) S)
      (fun _ => Classical.propDecidable _) Finset.univ).card = 45 := by
  let B1 : Finset (Fin 8 × Fin 8) := ({1, 5} : Finset (Fin 8)) ×ˢ ({1, 5} : Finset (Fin 8))
  let B2 : Finset (Fin 8 × Fin 8) :=
    ((({4, 5} : Finset (Fin 8)) ×ˢ ({4, 5} : Finset (Fin 8))).erase (5, 5))
  let B3 : Finset (Fin 8 × Fin 8) := {(2, 2), (5, 7), (7, 5)}
  let B4 : Finset (Fin 8 × Fin 8) := ({3, 6, 7} : Finset (Fin 8)) ×ˢ ({3, 6, 7} : Finset (Fin 8))
  have hne8 : ∀ {x y : Fin 8}, x.1 ≠ y.1 → x ≠ y := fun h he => h (congrArg Fin.val he)
  have hf2 : ∀ {x y : Fin 8}, x.1 ≠ y.1 → ({x, y} : Finset (Fin 8)).card = 2 := fun h => by
    rw [Finset.card_insert_of_notMem (by simpa using hne8 h), Finset.card_singleton]
  have hcB : (B1 ∪ B2 ∪ B3 ∪ B4).card = 19 := by
    have c1 : B1.card = 4 := by rw [Finset.card_product, hf2 (by norm_num)]
    have c2 : B2.card = 3 := by
      rw [Finset.card_erase_of_mem (by simp), Finset.card_product, hf2 (by norm_num)]
    have c3 : B3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;>
            exact absurd (congrArg (fun p : Fin 8 × Fin 8 => p.1.1) h) (by norm_num)),
        Finset.card_insert_of_notMem (by
          rw [Finset.mem_singleton]
          exact fun h => absurd (congrArg (fun p : Fin 8 × Fin 8 => p.2.1) h) (by norm_num)),
        Finset.card_singleton]
    have c4 : B4.card = 9 := by
      have h3 : ({3, 6, 7} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h) <;> exact hne8 (by norm_num) h), hf2 (by norm_num)]
      rw [Finset.card_product, h3]
    have h145 : ∀ {x : Fin 8}, x ∈ ({1, 5} : Finset (Fin 8)) ∪ {4, 5} →
        x.1 = 1 ∨ x.1 = 4 ∨ x.1 = 5 := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp
    have h12v : ∀ {p : Fin 8 × Fin 8}, p ∈ B1 ∪ B2 →
        (p.1.1 = 1 ∨ p.1.1 = 4 ∨ p.1.1 = 5) ∧ (p.2.1 = 1 ∨ p.2.1 = 4 ∨ p.2.1 = 5) := fun hp => by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact ⟨h145 (Finset.mem_union_left _ (Finset.mem_product.mp h1).1),
          h145 (Finset.mem_union_left _ (Finset.mem_product.mp h1).2)⟩
      · have h2p := (Finset.mem_erase.mp h2).2
        exact ⟨h145 (Finset.mem_union_right _ (Finset.mem_product.mp h2p).1),
          h145 (Finset.mem_union_right _ (Finset.mem_product.mp h2p).2)⟩
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      rcases Finset.mem_erase.mp h2 with ⟨hne, h2p⟩
      have e5 : ∀ {x : Fin 8}, x ∈ ({1, 5} : Finset (Fin 8)) → x ∈ ({4, 5} : Finset (Fin 8)) →
          x = 5 := by
        intro x u1 u2; simp only [Finset.mem_insert, Finset.mem_singleton] at u1 u2
        rcases u1 with rfl | rfl
        · rcases u2 with h | h <;> exact absurd h (hne8 (by norm_num))
        · rfl
      exact hne (Prod.ext (e5 (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2p).1)
        (e5 (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2p).2))
    · rw [Finset.disjoint_left]; intro p h12 h3
      rcases h12v h12 with ⟨ha, hb⟩
      simp only [B3, Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl <;> simp at ha hb
    · rw [Finset.disjoint_left]; intro p h123 h4
      have h367 : ∀ {x : Fin 8}, x ∈ ({3, 6, 7} : Finset (Fin 8)) →
          x.1 = 3 ∨ x.1 = 6 ∨ x.1 = 7 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have ha4 := h367 (Finset.mem_product.mp h4).1; have hb4 := h367 (Finset.mem_product.mp h4).2
      rcases Finset.mem_union.mp h123 with h12 | h3
      · have := (h12v h12).1; omega
      · simp only [B3, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl <;> simp at ha4 hb4
  classical
  have hset : (Finset.univ.filter fun p : Fin 8 × Fin 8 => tube23Bad p.1 p.2) =
      B1 ∪ B2 ∪ B3 ∪ B4 := by
    ext p; rcases p with ⟨a, b⟩
    have m1 : (a, b) ∈ B1 ↔ (a = 1 ∨ a = 5) ∧ (b = 1 ∨ b = 5) := by simp [B1]
    have m2 : (a, b) ∈ B2 ↔ ¬ (a = 5 ∧ b = 5) ∧ (a = 4 ∨ a = 5) ∧ (b = 4 ∨ b = 5) := by simp [B2]
    have m3 : (a, b) ∈ B3 ↔ (a = 2 ∧ b = 2) ∨ (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) := by simp [B3]
    have m4 : (a, b) ∈ B4 ↔ (a = 3 ∨ a = 6 ∨ a = 7) ∧ (b = 3 ∨ b = 6 ∨ b = 7) := by simp [B4]
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    simp only [Finset.mem_union, m1, m2, m3, m4, tube23Bad]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · by_cases h5 : a = 5 ∧ b = 5
        · exact Or.inl (Or.inl (Or.inl ⟨Or.inr h5.1, Or.inr h5.2⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨fun hn => h5 hn, h⟩))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · rcases h with ((h | ⟨_, h⟩) | (h | h | h)) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  let eq2 : Finset (Fin 2 × Fin 3) ≃ Fin 8 × Fin 8 :=
    (compMaskEquiv 2 3).trans
      { toFun := fun w => (w 0, w 1), invFun := fun p => ![p.1, p.2]
        left_inv := fun w => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hbij : (Finset.univ.filter fun S : Finset (Fin 2 × Fin 3) =>
      CoParetoAcyclic 2 3 (by omega) S).card =
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => ¬ tube23Bad p.1 p.2).card :=
    Finset.card_bij (fun S _ => eq2 S)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad] at hS ⊢; exact hS)
      (fun _ _ _ _ h => eq2.injective h)
      (fun p hp => ⟨eq2.symm p, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad] at hp ⊢
        simpa [eq2] using hp, eq2.apply_symm_apply p⟩)
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 8 × Fin 8))) (fun p => tube23Bad p.1 p.2)
  have huniv : (Finset.univ : Finset (Fin 8 × Fin 8)).card = 64 := by simp
  rw [hbij]; rw [hset, hcB, huniv] at hsum; omega

lemma tube_twoThree_classify :
    (∀ S : Finset (Fin 2 × Fin 3),
      (1 - tubeTransfer 2 3 (by omega) S).det = 1 ↔ CoParetoAcyclic 2 3 (by omega) S) ∧
    (∀ S : Finset (Fin 2 × Fin 3), (1 - tubeTransfer 2 3 (by omega) S).det ≠ -1) ∧
    (@Finset.filter (Finset (Fin 2 × Fin 3))
      (fun S => CoParetoAcyclic 2 3 (by omega) S)
      (fun S => Classical.propDecidable _) Finset.univ).card = 45 := by
  classical
  let bad2 : Fin 8 → Fin 8 → Prop := tube23Bad
  have hP : ∀ S : Finset (Fin 2 × Fin 3), tubeTransfer 2 3 (by omega) S =
      g3Mat (compMaskEquiv 2 3 S 1) * g3Mat (compMaskEquiv 2 3 S 0) := fun S => by
    simp [tubeTransfer, transferPrefix, compMaskEquiv_testBit, sliceTransfer_eq_g3Mat]
  have hbad_det := tube23_bad_det
  have hgood_ac : ∀ S : Finset (Fin 2 × Fin 3),
      ¬ bad2 (compMaskEquiv 2 3 S 0) (compMaskEquiv 2 3 S 1) →
      CoParetoAcyclic 2 3 (by omega) S := by
    rintro S hnb ⟨p, hp, cyc, hcyc⟩
    let w := compMaskEquiv 2 3 S
    have hec : ∀ t : Fin p, edge3Cond (by omega) w (cyc t)
        (cyc ⟨(t.1 + 1) % p, Nat.mod_lt _ hp⟩) := fun t => coParetoEdge_three_imp (hcyc t)
    have hnb_sym : ∀ i : Fin 2, ¬ bad2 (w i) (w ⟨(i.1 + 1) % 2, by omega⟩) := fun i => by
      fin_cases i
      · exact hnb
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hnb (Or.inl ⟨h2, h1⟩)
        · exact hnb (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact hnb (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact hnb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
        · exact hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))))
        · exact hnb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))
    have hmod2 : ∀ i : Fin 2,
        (⟨i.1 % 2, by omega⟩ : Fin 2) = i ∧
        (⟨(i.1 + 2) % 2, by omega⟩ : Fin 2) = i ∧
        (⟨(i.1 + 3) % 2, by omega⟩ : Fin 2) = ⟨(i.1 + 1) % 2, by omega⟩ :=
      fun i => by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
    rcases cycle_has_upward_or_const hp cyc with ⟨l₀, hconst⟩ | ⟨t, hup⟩
    · -- Constant layer `l₀ ∈ {0, 1, 2}`:
      have h0 := hec ⟨0, hp⟩
      let i := (cyc ⟨0, hp⟩).1
      let j : Fin 2 := ⟨(i.1 + 1) % 2, by omega⟩
      have h1 := hec ⟨1 % p, Nat.mod_lt _ hp⟩
      have hci : cyc ⟨0, hp⟩ = (i, l₀) := Prod.ext rfl (hconst _)
      have hl1 := hconst ⟨1 % p, Nat.mod_lt _ hp⟩
      have hl2 := hconst ⟨(1 % p + 1) % p, Nat.mod_lt _ hp⟩
      have hji : (⟨(j.1 + 1) % 2, by omega⟩ : Fin 2) = i := Fin.ext (by dsimp [j]; omega)
      have hj0 : (⟨j.1 % 2, by omega⟩ : Fin 2) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      have hi0e : (⟨i.1 % 2, by omega⟩ : Fin 2) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      fin_cases l₀
      · rw [hci] at h0; simp only [edge3Cond, hmod2, Fin.isValue] at h0
        rcases h0 with ⟨_, hb0, ⟨hnb1, _, hv0⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
        · have hwi : w i = 1 ∨ w i = 5 := by
            simp only [fin8_tb, Fin.ext_iff] at hb0 hnb1 ⊢; dsimp; have := (w i).2; omega
          rw [show cyc ⟨1 % p, Nat.mod_lt _ hp⟩ = (j, 0) from Prod.ext (congrArg Prod.fst hv0) hl1]
            at h1
          simp only [edge3Cond, hmod2, hji, Fin.isValue] at h1
          rcases h1 with ⟨_, hb0', ⟨hnb1', _, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩ |
            ⟨h, _⟩ | ⟨h, _⟩
          · have hwj : w j = 1 ∨ w j = 5 := by
              simp only [fin8_tb, Fin.ext_iff] at hb0' hnb1' ⊢; dsimp; have := (w j).2; omega
            exact hnb_sym i (Or.inl ⟨hwi, hwj⟩)
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
          · exact absurd h (by simp)
          · exact absurd h (by simp)
        · exact absurd ((congrArg Prod.snd h).symm.trans hl1) (by simp)
        · exact absurd ((congrArg Prod.snd h).symm.trans hl1) (by simp)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · rw [hci] at h0; simp only [edge3Cond, hmod2, Fin.isValue] at h0
        rcases h0 with ⟨h, _⟩ | ⟨_, hb1, ⟨hnb2, hnj0, hbj1, hcv⟩ | ⟨_, _, _, h⟩ |
          ⟨_, _, _, h⟩ | ⟨hb2, hj0', hj1', _, _⟩⟩ | ⟨h, _⟩
        · exact absurd h (by simp)
        · have hwi : w i = 2 ∨ w i = 3 := by
            simp only [fin8_tb, Fin.ext_iff] at hb1 hnb2 ⊢
            dsimp; have := (w i).2; omega
          have hwj26 : w j = 2 ∨ w j = 6 := by
            have hje : (⟨(i.1 + 1) % 2, by omega⟩ : Fin 2) = j := rfl
            simp only [hje, fin8_tb, Fin.ext_iff] at hnj0 hbj1 ⊢; dsimp; have := (w j).2; omega
          rw [show cyc ⟨1 % p, Nat.mod_lt _ hp⟩ = (j, 1) from Prod.ext (congrArg Prod.fst hcv) hl1]
            at h1
          simp only [edge3Cond, hmod2, hji, Fin.isValue] at h1
          rcases h1 with ⟨h, _⟩ | ⟨_, _, ⟨hnb2', hni0, _, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
            ⟨hb2', hi0', _, _, _⟩⟩ | ⟨h, _⟩
          · exact absurd h (by simp)
          · have hwi2 : w i = 2 := by rcases hwi with h | h <;> simp [h, Nat.testBit] at hni0 ⊢
            have hwj2 : w j = 2 := by rcases hwj26 with h | h <;> simp [h, Nat.testBit] at hnb2' ⊢
            exact hnb_sym i (Or.inr (Or.inr (Or.inl ⟨hwi2, hwj2⟩)))
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
          · have hwi3 : w i = 3 := by rcases hwi with h | h <;> simp [h, Nat.testBit] at hi0' ⊢
            have hwj6 : w j = 6 := by rcases hwj26 with h | h <;> simp [h, Nat.testBit] at hb2' ⊢
            exact hnb_sym i (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨Or.inl hwi3, Or.inr (Or.inl hwj6)⟩))))
          · exact absurd h (by simp)
        · exact absurd ((congrArg Prod.snd h).symm.trans hl1) (by simp)
        · exact absurd ((congrArg Prod.snd h).symm.trans hl1) (by simp)
        · have hwi67 : w i = 3 ∨ w i = 6 ∨ w i = 7 := by
            simp only [fin8_tb, Fin.ext_iff] at hb1 hb2 ⊢; dsimp; have := (w i).2; omega
          have hwj37 : w j = 3 ∨ w j = 6 ∨ w j = 7 := by
            have hje : (⟨(i.1 + 1) % 2, by omega⟩ : Fin 2) = j := rfl
            simp only [hje, fin8_tb, Fin.ext_iff] at hj0' hj1' ⊢; dsimp; have := (w j).2; omega
          exact hnb_sym i (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwi67, hwj37⟩))))
        · exact absurd h (by simp)
      · rw [hci] at h0; simp only [edge3Cond, hmod2, Fin.isValue] at h0
        rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨hnj1, hj2, hcv⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · have hwj : w j = 4 ∨ w j = 5 := by
            have hje : (⟨(i.1 + 1) % 2, by omega⟩ : Fin 2) = j := rfl
            simp only [hje, fin8_tb, Fin.ext_iff] at hnj1 hj2 ⊢; dsimp; have := (w j).2; omega
          rw [show cyc ⟨1 % p, Nat.mod_lt _ hp⟩ = (j, 2) from Prod.ext (congrArg Prod.fst hcv) hl1]
            at h1
          simp only [edge3Cond, hmod2, hji, Fin.isValue] at h1
          rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨hni1, hi2, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · have hwi : w i = 4 ∨ w i = 5 := by
              simp only [fin8_tb, Fin.ext_iff] at hni1 hi2 ⊢; dsimp; have := (w i).2; omega
            exact hnb_sym i (Or.inr (Or.inl ⟨hwi, hwj⟩))
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
          · exact absurd ((congrArg Prod.snd h).symm.trans hl2) (by simp)
        · have h' : (cyc ⟨1 % p, Nat.mod_lt _ hp⟩).2 = 1 := by
            simpa [zero_add] using congrArg Prod.snd h
          exact absurd (h'.symm.trans hl1) (by simp)
        · have h' : (cyc ⟨1 % p, Nat.mod_lt _ hp⟩).2 = 0 := by
            simpa [zero_add] using congrArg Prod.snd h
          exact absurd (h'.symm.trans hl1) (by simp)
    · -- Upward edge `cyc t → cyc t₁`: next edge `cyc t₁ → cyc t₂` contradicts `¬ bad2`.
      let t₁ : Fin p := ⟨(t.1 + 1) % p, Nat.mod_lt _ hp⟩
      have h0 := hec t; have h1 := hec t₁
      let i := (cyc t).1
      let j : Fin 2 := ⟨(i.1 + 1) % 2, by omega⟩
      have hji : (⟨(j.1 + 1) % 2, by omega⟩ : Fin 2) = i := by
        apply Fin.ext; dsimp only [j]; omega
      have hnbi := hnb_sym i
      have hwi_eq : (⟨i.1 % 2, by omega⟩ : Fin 2) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      have hwj_eq : (⟨j.1 % 2, by omega⟩ : Fin 2) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      dsimp only [edge3Cond] at h0
      simp only [show (cyc t).1 = i from rfl, hwi_eq,
        show (⟨(i.1 + 1) % 2, by omega⟩ : Fin 2) = j from rfl] at h0
      rcases h0 with ⟨hl, hb0, ⟨_, _, hv⟩ | ⟨hb1, hnb2, hj1, hv⟩ | ⟨hb1, hb2, hj2, hv⟩⟩ |
        ⟨hl, hb1, ⟨_, _, _, hv⟩ | ⟨hb2, hnj, hj2, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, _, hv⟩⟩ |
        ⟨hl, _, ⟨_, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩⟩
      · rw [hl, hv] at hup; simp at hup
      · have hwi : w i = 3 := by
          simp only [fin8_tb, Fin.ext_iff] at hb0 hb1 hnb2 ⊢; dsimp; have := (w i).2; omega
        have hwj : w j = 2 := by
          have hj367 : w j ≠ 3 ∧ w j ≠ 6 ∧ w j ≠ 7 :=
            ⟨fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hwi, Or.inl h⟩)))),
             fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hwi, Or.inr (Or.inl h)⟩)))),
             fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hwi, Or.inr (Or.inr h)⟩))))⟩
          simp only [fin8_tb, Fin.ext_iff] at hj1 hj367 ⊢; dsimp at hj367 ⊢; have := (w j).2; omega
        rw [hv] at h1; dsimp only [edge3Cond] at h1
        simp [hji, hwj_eq, hwi, hwj, Nat.testBit] at h1
      · have hwi : w i = 7 := by
          simp only [fin8_tb, Fin.ext_iff] at hb0 hb1 hb2 ⊢; dsimp; have := (w i).2; omega
        have hwj : w j = 4 := by
          have hj567 : w j ≠ 5 ∧ w j ≠ 6 ∧ w j ≠ 7 :=
            ⟨fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwi, h⟩))))),
             fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl
               ⟨Or.inr (Or.inr hwi), Or.inr (Or.inl h)⟩)))),
             fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl
               ⟨Or.inr (Or.inr hwi), Or.inr (Or.inr h)⟩))))⟩
          simp only [fin8_tb, Fin.ext_iff] at hj2 hj567 ⊢; dsimp at hj567 ⊢; have := (w j).2; omega
        rw [hv] at h1; dsimp only [edge3Cond] at h1
        simp [hji, hwj_eq, hwi, hwj, Nat.testBit] at h1
      · rw [hl, hv] at hup; simp at hup
      · have hwi : w i = 6 ∨ w i = 7 := by
          simp only [fin8_tb, Fin.ext_iff] at hb1 hb2 ⊢; dsimp; have := (w i).2; omega
        have hwj : w j = 4 ∨ (w i = 6 ∧ w j = 5) := by
          have hj45 : w j = 4 ∨ w j = 5 := by
            have hj67 : w j ≠ 6 ∧ w j ≠ 7 :=
              ⟨fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr hwi, Or.inr (Or.inl h)⟩)))),
               fun h => hnbi (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr hwi, Or.inr (Or.inr h)⟩))))⟩
            simp only [fin8_tb, Fin.ext_iff] at hj2 hj67 ⊢; dsimp at hj67 ⊢; have := (w j).2; omega
          rcases hj45 with h4 | h5
          · exact Or.inl h4
          · rcases hwi with h6 | h7
            · exact Or.inr ⟨h6, h5⟩
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, h5⟩))))) hnbi
        rw [hv] at h1; dsimp only [edge3Cond] at h1
        rcases hwj with hwj | ⟨hwi', hwj⟩
        · rcases hwi with hwi' | hwi' <;>
            simp [hji, hwj_eq, hwi', hwj, Nat.testBit] at h1
        · have hj1e : (⟨(j.1 + 1) % 2, by omega⟩ : Fin 2) = i := hji
          simp [hmod2, hj1e, hwi', hwj, Nat.testBit] at h1
      · rw [hl, hv] at hup; simp at hup
      · rw [hl, hv] at hup; simp at hup
      · rw [hl, hv] at hup; simp at hup
      · rw [hl, hv] at hup; simp at hup
      · rw [hl, hv] at hup; simp at hup
  have hiff : ∀ S : Finset (Fin 2 × Fin 3), CoParetoAcyclic 2 3 (by omega) S ↔
      ¬ bad2 (compMaskEquiv 2 3 S 0) (compMaskEquiv 2 3 S 1) := fun S =>
    ⟨fun hac hb => (hbad_det _ _ hb).1
      (hP S ▸ coParetoAcyclic_det_eq_one (by omega) (by omega) hac), hgood_ac S⟩
  refine ⟨fun S => ⟨fun hd => (hiff S).mpr fun hb => (hbad_det _ _ hb).1 (hP S ▸ hd),
      coParetoAcyclic_det_eq_one (by omega) (by omega)⟩,
    fun S => by
      by_cases hb : bad2 (compMaskEquiv 2 3 S 0) (compMaskEquiv 2 3 S 1)
      · rw [hP S]; exact (hbad_det _ _ hb).2
      · rw [coParetoAcyclic_det_eq_one (by omega) (by omega) (hgood_ac S hb)]; omega, ?_⟩
  exact tube23_good_card hiff

/-- Cyclic rotation on triples `Fin 8 × Fin 8 × Fin 8`. -/
private def rot3 : Fin 3 → Fin 8 × Fin 8 × Fin 8 → Fin 8 × Fin 8 × Fin 8
  | 0, (a, b, c) => (a, b, c)
  | 1, (a, b, c) => (b, c, a)
  | 2, (a, b, c) => (c, a, b)

private def t33Cl4 : Fin 8 × Fin 8 × Fin 8 → Prop := fun ⟨x, y, z⟩ =>
  (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ y = 3 ∧ (z = 2 ∨ z = 3 ∨ z = 6 ∨ z = 7) ∧
    ¬ (x = 7 ∧ z = 7)

private def t33Cl5 : Fin 8 × Fin 8 × Fin 8 → Prop := fun ⟨x, y, z⟩ =>
  (x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7) ∧ y = 6 ∧ (z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7) ∧
    ¬ (x = 7 ∧ z = 7)

private def t33Cl6 (p : Fin 8 × Fin 8 × Fin 8) : Prop :=
  p = (2, 6, 3) ∨ p = (5, 7, 5) ∨ p = (5, 7, 7)

private def t33Bad (p : Fin 8 × Fin 8 × Fin 8) : Prop :=
  ((p.1 = 1 ∨ p.1 = 5) ∧ (p.2.1 = 1 ∨ p.2.1 = 5) ∧ (p.2.2 = 1 ∨ p.2.2 = 5)) ∨
  ((p.1 = 4 ∨ p.1 = 5) ∧ (p.2.1 = 4 ∨ p.2.1 = 5) ∧ (p.2.2 = 4 ∨ p.2.2 = 5)) ∨
  (p.1 = 2 ∧ p.2.1 = 2 ∧ p.2.2 = 2) ∨ (p.1 = 7 ∧ p.2.1 = 7 ∧ p.2.2 = 7) ∨
  (∃ r : Fin 3, t33Cl4 (rot3 r p)) ∨ (∃ r : Fin 3, t33Cl5 (rot3 r p)) ∨
  (∃ r : Fin 3, t33Cl6 (rot3 r p))

private def t33Det : Fin 8 × Fin 8 × Fin 8 → ℤ := fun ⟨a, b, c⟩ =>
  (1 - g3Mat c * (g3Mat b * g3Mat a)).det

private lemma det3_one_sub_comm (X Y : Matrix (Fin 3) (Fin 3) ℤ) :
    (1 - X * Y).det = (1 - Y * X).det := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    show (2 : Fin 3) ≠ 0 by simp, show (2 : Fin 3) ≠ 1 by simp,
    show (0 : Fin 3) ≠ 2 by simp, show (1 : Fin 3) ≠ 2 by simp]; ring1

private lemma t33_bad_det (p : Fin 8 × Fin 8 × Fin 8) (hb : t33Bad p) : t33Det p ≠ 1 := by
  have hrot : ∀ (r : Fin 3) (q : Fin 8 × Fin 8 × Fin 8), t33Det (rot3 r q) = t33Det q := by
    intro r ⟨a, b, c⟩; fin_cases r
    · rfl
    · dsimp only [rot3, t33Det]; rw [det3_one_sub_comm (g3Mat a) (g3Mat c * g3Mat b), mul_assoc]
    · dsimp only [rot3, t33Det]; rw [← mul_assoc (g3Mat b),
        det3_one_sub_comm (g3Mat b * g3Mat a) (g3Mat c)]
  rcases p with ⟨a, b, c⟩
  rcases hb with h1 | h2 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases h1 with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp [t33Det, g3Mat, Matrix.det_fin_three]
  · rcases h2 with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp [t33Det, g3Mat, Matrix.det_fin_three]
  · simp [t33Det, g3Mat, Matrix.det_fin_three]
  · simp [t33Det, g3Mat, Matrix.det_fin_three]
  · rw [← hrot r]; generalize rot3 r (a, b, c) = q at hr
    rcases q with ⟨x, y, z⟩
    rcases hr with ⟨rfl | rfl | rfl | rfl, rfl, rfl | rfl | rfl | rfl, hn⟩ <;> first
      | exact absurd ⟨rfl, rfl⟩ hn | simp [t33Det, g3Mat, Matrix.det_fin_three]
  · rw [← hrot r]; generalize rot3 r (a, b, c) = q at hr
    rcases q with ⟨x, y, z⟩
    rcases hr with ⟨rfl | rfl | rfl | rfl, rfl, rfl | rfl | rfl | rfl, hn⟩ <;> first
      | exact absurd ⟨rfl, rfl⟩ hn | simp [t33Det, g3Mat, Matrix.det_fin_three]
  · rw [← hrot r]; rcases hr with h | h | h <;> rw [h] <;>
      simp [t33Det, g3Mat, Matrix.det_fin_three]

private lemma t33_good_ac (S : Finset (Fin 3 × Fin 3))
    (hnb : ¬ t33Bad (compMaskEquiv 3 3 S 0, compMaskEquiv 3 3 S 1, compMaskEquiv 3 3 S 2)) :
    CoParetoAcyclic 3 3 (by omega) S := by
  let cl4 := t33Cl4; let cl5 := t33Cl5; let cl6 := t33Cl6; let bad3 := t33Bad
  have hrot_add : ∀ r₁ r₂ : Fin 3, ∀ p, rot3 r₁ (rot3 r₂ p) = rot3 (r₁ + r₂) p := by
    intro r₁ r₂ ⟨a, b, c⟩; fin_cases r₁ <;> fin_cases r₂ <;> rfl
  have hbad_rot : ∀ (r : Fin 3) p, bad3 (rot3 r p) → bad3 p := by
    intro r ⟨a, b, c⟩ hb
    rcases hb with h1 | h2 | h3 | h4 | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · refine Or.inl ?_; fin_cases r
      · exact h1
      · exact ⟨h1.2.2, h1.1, h1.2.1⟩
      · exact ⟨h1.2.1, h1.2.2, h1.1⟩
    · refine Or.inr (Or.inl ?_); fin_cases r
      · exact h2
      · exact ⟨h2.2.2, h2.1, h2.2.1⟩
      · exact ⟨h2.2.1, h2.2.2, h2.1⟩
    · refine Or.inr (Or.inr (Or.inl ?_)); fin_cases r
      · exact h3
      · exact ⟨h3.2.2, h3.1, h3.2.1⟩
      · exact ⟨h3.2.1, h3.2.2, h3.1⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); fin_cases r
      · exact h4
      · exact ⟨h4.2.2, h4.1, h4.2.1⟩
      · exact ⟨h4.2.1, h4.2.2, h4.1⟩
    · rw [hrot_add] at hs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s + r, hs⟩))))
    · rw [hrot_add] at hs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s + r, hs⟩)))))
    · rw [hrot_add] at hs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s + r, hs⟩)))))
  rintro ⟨p, hp, cyc, hcyc⟩
  let w := compMaskEquiv 3 3 S
  have hec : ∀ t : Fin p, edge3Cond (by omega) w (cyc t)
      (cyc ⟨(t.1 + 1) % p, Nat.mod_lt _ hp⟩) := fun t => coParetoEdge_three_imp (hcyc t)
  have hsh : ∀ i : Fin 3, ¬ bad3 (w i, w (i + 1), w (i + 2)) := fun i hb =>
    hnb (by
      fin_cases i
      · exact hb
      · exact hbad_rot 1 (p := (w 0, w 1, w 2)) hb
      · exact hbad_rot 2 (p := (w 0, w 1, w 2)) hb)
  have hm3 : ∀ (i : Fin 3) (d : ℕ), (⟨(i.1 + d) % 3, by omega⟩ : Fin 3) =
      i + ⟨d % 3, by omega⟩ := fun i d => by
    apply Fin.ext; change (i.1 + d) % 3 = (i.1 + d % 3) % 3; simp [Nat.add_mod]
  have hm30 : ∀ i : Fin 3, (⟨i.1 % 3, by omega⟩ : Fin 3) = i :=
    fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hk1 : (⟨1 % 3, by omega⟩ : Fin 3) = 1 := rfl
  have hk2 : (⟨2 % 3, by omega⟩ : Fin 3) = 2 := rfl
  have hk3 : (⟨3 % 3, by omega⟩ : Fin 3) = 0 := rfl
  have ncl4 : ∀ a b c, ¬ bad3 (a, b, c) → ¬ cl4 (a, b, c) :=
    fun a b c h hc => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hc⟩)))))
  have ncl5 : ∀ a b c, ¬ bad3 (a, b, c) → ¬ cl5 (a, b, c) :=
    fun a b c h hc => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hc⟩))))))
  have ncl6 : ∀ a b c, ¬ bad3 (a, b, c) → ¬ cl6 (a, b, c) :=
    fun a b c h hc => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hc⟩))))))
  let nxt : Fin p → Fin p := fun s => ⟨(s.1 + 1) % p, Nat.mod_lt _ hp⟩
  rcases cycle_has_upward_or_const hp cyc with ⟨l₀, hconst⟩ | ⟨t, hup⟩
  · -- Constant layer `l₀ ∈ {0, 1, 2}`:
    have step_all : ∀ (P : Fin 3 → Prop) (d : Fin 3), d = 1 ∨ d = 2 →
        (∀ s : Fin p, P (cyc s).1 ∧ (cyc (nxt s)).1 = (cyc s).1 + d) → ∀ i : Fin 3, P i := by
      intro P d hd hs i
      have h0 := (hs ⟨0, hp⟩).1
      have h1 := (hs (nxt ⟨0, hp⟩)).1; rw [(hs ⟨0, hp⟩).2] at h1
      have h2 := (hs (nxt (nxt ⟨0, hp⟩))).1; rw [(hs (nxt ⟨0, hp⟩)).2, (hs ⟨0, hp⟩).2] at h2
      generalize (cyc ⟨0, hp⟩).1 = i₀ at h0 h1 h2
      rcases hd with rfl | rfl <;> fin_cases i₀ <;> fin_cases i <;> assumption
    fin_cases l₀
    · have hall : ∀ i : Fin 3, w i = 1 ∨ w i = 5 :=
        step_all _ 1 (Or.inl rfl) fun s => by
          have hs := hec s; let i := (cyc s).1
          rw [show cyc s = (i, 0) from Prod.ext rfl (hconst s)] at hs
          have hl' := hconst (nxt s); dsimp only [edge3Cond] at hs
          simp only [hm3, hm30, hk1, hk2, hk3, Fin.isValue] at hs
          rcases hs with ⟨_, hb0, ⟨hnb1, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩⟩ |
            ⟨h, _⟩ | ⟨h, _⟩
          · refine ⟨?_, congrArg Prod.fst hv⟩
            change w i = 1 ∨ w i = 5; simp only [fin8_tb, Fin.ext_iff] at hb0 hnb1 ⊢
            dsimp; have := (w i).2; omega
          · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
          · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
          · exact absurd h (by simp)
          · exact absurd h (by simp)
      exact hnb (Or.inl ⟨hall 0, hall 1, hall 2⟩)
    · have h1s : ∀ s : Fin p,
          let i := (cyc s).1
          ((w i = 2 ∨ w i = 3) ∧ (w (i + 1) = 2 ∨ w (i + 1) = 6) ∧ (cyc (nxt s)).1 = i + 1) ∨
          ((w i = 6 ∨ w i = 7) ∧ (w (i + 1) = 3 ∨ w (i + 1) = 7) ∧
            (cyc (nxt s)).1 = i + 2) := fun s => by
        have hs := hec s; let i := (cyc s).1
        rw [show cyc s = (i, 1) from Prod.ext rfl (hconst s)] at hs
        have hl' := hconst (nxt s); dsimp only [edge3Cond] at hs
        simp only [hm3, hm30, hk1, hk2, hk3, Fin.isValue] at hs
        rcases hs with ⟨h, _⟩ | ⟨_, hb1, ⟨hnb2, hn10, h11, hv⟩ | ⟨_, _, _, hv⟩ |
          ⟨_, _, _, hv⟩ | ⟨hb2, h10, h11, _, hv⟩⟩ | ⟨h, _⟩
        · exact absurd h (by simp)
        · refine Or.inl ⟨?_, ?_, congrArg Prod.fst hv⟩
          · change w i = 2 ∨ w i = 3; simp only [fin8_tb, Fin.ext_iff] at hb1 hnb2 ⊢
            dsimp; have := (w i).2; omega
          · change w (i + 1) = 2 ∨ w (i + 1) = 6; simp only [fin8_tb, Fin.ext_iff] at hn10 h11 ⊢
            dsimp; have := (w (i + 1)).2; omega
        · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
        · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
        · refine Or.inr ⟨?_, ?_, congrArg Prod.fst hv⟩
          · change w i = 6 ∨ w i = 7; simp only [fin8_tb, Fin.ext_iff] at hb1 hb2 ⊢
            dsimp; have := (w i).2; omega
          · change w (i + 1) = 3 ∨ w (i + 1) = 7; simp only [fin8_tb, Fin.ext_iff] at h10 h11 ⊢
            dsimp; have := (w (i + 1)).2; omega
        · exact absurd h (by simp)
      let P1 : Fin p → Prop := fun s =>
        ((w (cyc s).1 : Fin 8) = 2 ∨ (w (cyc s).1 : Fin 8) = 3) ∧
        ((w ((cyc s).1 + 1) : Fin 8) = 2 ∨ (w ((cyc s).1 + 1) : Fin 8) = 6)
      by_cases hall1 : ∀ s : Fin p, P1 s ∧ (cyc (nxt s)).1 = (cyc s).1 + 1
      · have hA := step_all (fun i => (w i : Fin 8) = 2 ∨ (w i : Fin 8) = 3) 1 (Or.inl rfl)
          fun s => ⟨(hall1 s).1.1, (hall1 s).2⟩
        have hB := step_all (fun i => (w (i + 1) : Fin 8) = 2 ∨ (w (i + 1) : Fin 8) = 6) 1
          (Or.inl rfl) fun s => ⟨(hall1 s).1.2, (hall1 s).2⟩
        have h2 : ∀ i : Fin 3, (w i : Fin 8) = 2 := fun i => by
          have u1 := hA i; have u2 := hB (i + 2)
          rw [show i + 2 + 1 = i by fin_cases i <;> rfl] at u2
          rcases u1 with h | h <;> rcases u2 with h' | h' <;> first
            | exact h | exact absurd (congrArg Fin.val (h.symm.trans h')) (by norm_num)
        exact hnb (Or.inr (Or.inr (Or.inl ⟨h2 0, h2 1, h2 2⟩)))
      · by_cases hall2 : ∀ s : Fin p, ((w (cyc s).1 : Fin 8) = 6 ∨ (w (cyc s).1 : Fin 8) = 7) ∧
            ((w ((cyc s).1 + 1) : Fin 8) = 3 ∨ (w ((cyc s).1 + 1) : Fin 8) = 7) ∧
            (cyc (nxt s)).1 = (cyc s).1 + 2
        · have hA := step_all (fun i => (w i : Fin 8) = 6 ∨ (w i : Fin 8) = 7) 2 (Or.inr rfl)
            fun s => ⟨(hall2 s).1, (hall2 s).2.2⟩
          have hB := step_all (fun i => (w (i + 1) : Fin 8) = 3 ∨ (w (i + 1) : Fin 8) = 7) 2
            (Or.inr rfl) fun s => ⟨(hall2 s).2.1, (hall2 s).2.2⟩
          have h7 : ∀ i : Fin 3, (w i : Fin 8) = 7 := fun i => by
            have u1 := hA i; have u2 := hB (i + 2)
            rw [show i + 2 + 1 = i by fin_cases i <;> rfl] at u2
            rcases u1 with h | h <;> rcases u2 with h' | h' <;> first
              | exact h | exact absurd (congrArg Fin.val (h.symm.trans h')) (by norm_num)
          exact hnb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7 0, h7 1, h7 2⟩))))
        · have hmix : ∃ s : Fin p, P1 s ∧ (cyc (nxt s)).1 = (cyc s).1 + 1 ∧
              ((w (cyc (nxt s)).1 : Fin 8) = 6 ∨ (w (cyc (nxt s)).1 : Fin 8) = 7) ∧
              ((w ((cyc (nxt s)).1 + 1) : Fin 8) = 3 ∨
                (w ((cyc (nxt s)).1 + 1) : Fin 8) = 7) := by
            by_contra hnm
            have hclosed : ∀ s : Fin p, P1 s ∧ (cyc (nxt s)).1 = (cyc s).1 + 1 →
                P1 (nxt s) ∧ (cyc (nxt (nxt s))).1 = (cyc (nxt s)).1 + 1 := fun s hs1 => by
              rcases h1s (nxt s) with ⟨u1, u2, u3⟩ | ⟨u1, u2, _⟩
              · exact ⟨⟨u1, u2⟩, u3⟩
              · exact False.elim (hnm ⟨s, hs1.1, hs1.2, u1, u2⟩)
            have hex1 : ∃ s₀ : Fin p, P1 s₀ ∧ (cyc (nxt s₀)).1 = (cyc s₀).1 + 1 := by
              by_contra hn1; refine hall2 fun s => ?_
              rcases h1s s with ⟨u1, u2, u3⟩ | hr
              · exact False.elim (hn1 ⟨s, ⟨u1, u2⟩, u3⟩)
              · exact hr
            rcases hex1 with ⟨s₀, hs₀⟩
            have hiter : ∀ k : ℕ, let sk : Fin p := ⟨(s₀.1 + k) % p, Nat.mod_lt _ hp⟩
                P1 sk ∧ (cyc (nxt sk)).1 = (cyc sk).1 + 1 := by
              intro k; induction k with
              | zero => simpa [Nat.mod_eq_of_lt s₀.2] using hs₀
              | succ k ih =>
                have := hclosed _ ih
                have heq : nxt ⟨(s₀.1 + k) % p, Nat.mod_lt _ hp⟩ =
                    ⟨(s₀.1 + (k + 1)) % p, Nat.mod_lt _ hp⟩ :=
                  Fin.ext (by simp [nxt, Nat.mod_add_mod, add_assoc])
                rwa [heq] at this
            refine hall1 fun s => ?_
            simpa [show (s₀.1 + (s.1 + p - s₀.1)) % p = s.1 by
              rw [show s₀.1 + (s.1 + p - s₀.1) = s.1 + p by have := s₀.2; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt s.2]] using hiter (s.1 + p - s₀.1)
          rcases hmix with ⟨s, ⟨hwi, hw126⟩, hnx, hw1, hw2⟩
          set i := (cyc s).1
          rw [hnx] at hw1 hw2
          have hw16 : (w (i + 1) : Fin 8) = 6 := by
            rcases hw126 with h1 | h1
            · rcases hw1 with h2 | h2 <;>
                exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by norm_num)
            · exact h1
          rw [add_assoc i 1 1] at hw2
          rcases hwi with hwi2 | hwi3
          · rcases hw2 with hw23 | hw27
            · exact ncl6 _ _ _ (hsh i) (Or.inl (Prod.ext hwi2 (Prod.ext hw16 hw23)))
            · exact ncl5 _ _ _ (hsh i)
                ⟨Or.inl hwi2, hw16, Or.inr (Or.inr (Or.inr hw27)),
                  fun ⟨h, _⟩ => absurd (congrArg Fin.val (hwi2.symm.trans h)) (by norm_num)⟩
          · rcases hw2 with hw23 | hw27
            · exact ncl4 _ _ _ (hsh (i + 2))
                ⟨Or.inr (Or.inl hw23),
                 by rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]; exact hwi3,
                 by rw [add_assoc, show (2 : Fin 3) + 2 = 1 from rfl]
                    exact Or.inr (Or.inr (Or.inl hw16)),
                 fun ⟨h, _⟩ => absurd (congrArg Fin.val (hw23.symm.trans h)) (by norm_num)⟩
            · exact ncl5 _ _ _ (hsh i)
                ⟨Or.inr (Or.inl hwi3), hw16, Or.inr (Or.inr (Or.inr hw27)),
                  fun ⟨h, _⟩ => absurd (congrArg Fin.val (hwi3.symm.trans h)) (by norm_num)⟩
    · have hall : ∀ i : Fin 3, w (i + 1) = 4 ∨ w (i + 1) = 5 :=
        step_all _ 1 (Or.inl rfl) fun s => by
          have hs := hec s; let i := (cyc s).1
          rw [show cyc s = (i, 2) from Prod.ext rfl (hconst s)] at hs
          have hl' := hconst (nxt s); dsimp only [edge3Cond] at hs
          simp only [hm3, hm30, hk1, hk2, hk3, Fin.isValue] at hs
          rcases hs with ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, _, ⟨hn11, h12, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩⟩
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · refine ⟨?_, congrArg Prod.fst hv⟩
            change w (i + 1) = 4 ∨ w (i + 1) = 5; simp only [fin8_tb, Fin.ext_iff] at hn11 h12 ⊢
            dsimp; have := (w (i + 1)).2; omega
          · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
          · exact absurd ((congrArg Prod.snd hv).symm.trans hl') (by simp)
      exact hnb (Or.inr (Or.inl ⟨hall 2, hall 0, hall 1⟩))
  · -- Upward edge `cyc t → cyc t₁`: no `3`-step continuation exists when `¬ bad3`.
    let i := (cyc t).1
    let a : Fin 8 := w i; let b : Fin 8 := w (i + 1); let c : Fin 8 := w (i + 2)
    have h0 : ¬ bad3 (a, b, c) := hsh i
    have h1 : ¬ bad3 (b, c, a) := by
      simpa [a, b, c, add_assoc, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, add_zero] using hsh (i + 1)
    have h2 : ¬ bad3 (c, a, b) := by
      simpa [a, b, c, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, add_zero] using hsh (i + 2)
    let stp (x y z : Fin 8) (d l : Fin 3) (dl : Fin 3 × Fin 3) : Prop :=
      (l = 0 ∧ x.1.testBit 0 = true ∧
        ((¬ x.1.testBit 1 = true ∧ y.1.testBit 0 = true ∧ dl = (d + 1, 0)) ∨
         (x.1.testBit 1 = true ∧ ¬ x.1.testBit 2 = true ∧ y.1.testBit 1 = true ∧
           dl = (d + 1, 1)) ∨
         (x.1.testBit 1 = true ∧ x.1.testBit 2 = true ∧ y.1.testBit 2 = true ∧
           dl = (d + 1, 2)))) ∨
      (l = 1 ∧ x.1.testBit 1 = true ∧
        ((¬ x.1.testBit 2 = true ∧ ¬ y.1.testBit 0 = true ∧ y.1.testBit 1 = true ∧
           dl = (d + 1, 1)) ∨
         (x.1.testBit 2 = true ∧ (¬ y.1.testBit 0 = true ∨ ¬ y.1.testBit 1 = true) ∧
           y.1.testBit 2 = true ∧ dl = (d + 1, 2)) ∨
         (y.1.testBit 0 = true ∧ (¬ x.1.testBit 2 = true ∨ ¬ y.1.testBit 1 = true) ∧
           z.1.testBit 0 = true ∧ dl = (d + 2, 0)) ∨
         (x.1.testBit 2 = true ∧ y.1.testBit 0 = true ∧ y.1.testBit 1 = true ∧
           z.1.testBit 1 = true ∧ dl = (d + 2, 1)))) ∨
      (l = 2 ∧ x.1.testBit 2 = true ∧
        ((¬ y.1.testBit 1 = true ∧ y.1.testBit 2 = true ∧ dl = (d + 1, 2)) ∨
         (y.1.testBit 1 = true ∧ ¬ z.1.testBit 0 = true ∧ z.1.testBit 1 = true ∧
           dl = (d + 2, 1)) ∨
         (y.1.testBit 1 = true ∧ z.1.testBit 0 = true ∧ x.1.testBit 0 = true ∧
           dl = (d + 0, 0))))
    let wf : Fin 3 → Fin 8 | 0 => a | 1 => b | 2 => c
    have hwf : ∀ d : Fin 3, (w (i + d) : Fin 8) = wf d := by
      intro d; fin_cases d
      · exact congrArg (fun s => (w s : Fin 8)) (add_zero i)
      · rfl
      · rfl
    have hstp : ∀ (s : Fin p) (d l : Fin 3), cyc s = (i + d, l) →
        ∃ dl : Fin 3 × Fin 3, cyc (nxt s) = (i + dl.1, dl.2) ∧
          stp (wf d) (wf (d + 1)) (wf (d + 2)) d l dl := by
      intro s d l hs
      refine ⟨((cyc (nxt s)).1 - i, (cyc (nxt s)).2), Prod.ext (by simp) rfl, ?_⟩
      have h := hec s; rw [hs] at h; dsimp only [edge3Cond] at h
      simp only [hm3, hm30, hk1, hk2, hk3, Fin.isValue] at h
      have hpa : ∀ (k l' : Fin 3), cyc (nxt s) = (i + d + k, l') ↔
          ((cyc (nxt s)).1 - i, (cyc (nxt s)).2) = (d + k, l') := fun k l' =>
        ⟨fun he => by rw [he]; exact Prod.ext (by dsimp; abel) rfl,
         fun he => Prod.ext (by have u : (cyc (nxt s)).1 - i = d + k := (Prod.mk.inj he).1
                                dsimp; rw [add_assoc, ← u]; abel) (Prod.mk.inj he).2⟩
      have hw0' : (w (i + d) : Fin 8) = wf d := hwf d
      have hw1' : (w (i + d + 1) : Fin 8) = wf (d + 1) := by rw [add_assoc]; exact hwf (d + 1)
      have hw2' : (w (i + d + 2) : Fin 8) = wf (d + 2) := by rw [add_assoc]; exact hwf (d + 2)
      change stp (wf d) (wf (d + 1)) (wf (d + 2)) d l ((cyc (nxt s)).1 - i, (cyc (nxt s)).2)
      dsimp only [stp]; rw [← hw0', ← hw1', ← hw2']
      have h00 := hpa 0 0; have h01 := hpa 0 1; have h02 := hpa 0 2
      simp only [add_zero] at h00 h01 h02
      simpa only [← hpa 1 0, ← hpa 1 1, ← hpa 1 2, ← hpa 2 0, ← hpa 2 1, ← hpa 2 2,
        ← h00, ← h01, ← h02, add_zero, nxt] using h
    have no1 : ∀ (d l : Fin 3) (x y z : Fin 8), wf d = x → wf (d + 1) = y → wf (d + 2) = z →
        (∀ dl, ¬ stp x y z d l dl) → ∀ s, cyc s = (i + d, l) → False :=
      fun d l x y z hx hy hz hn s hs => by
        rcases hstp s d l hs with ⟨dl, _, h⟩; rw [hx, hy, hz] at h; exact hn dl h
    have step1 : ∀ (d l d' l' : Fin 3) (x y z : Fin 8), wf d = x → wf (d + 1) = y →
        wf (d + 2) = z → (∀ dl, stp x y z d l dl → dl = (d', l')) →
        ∀ s, cyc s = (i + d, l) → cyc (nxt s) = (i + d', l') :=
      fun d l d' l' x y z hx hy hz hu s hs => by
        rcases hstp s d l hs with ⟨dl, hc', h⟩; rw [hx, hy, hz] at h; rw [hu dl h] at hc'; exact hc'
    have tbm : ∀ {m : Fin 8},
        (m.1.testBit 0 = true ↔ m.1 % 2 = 1) ∧ (m.1.testBit 1 = true ↔ m.1 / 2 % 2 = 1) ∧
        (m.1.testBit 2 = true ↔ m.1 / 4 % 2 = 1) := fun {m} => fin8_tb m
    have ne8 : ∀ {x y : Fin 8}, x.1 ≠ y.1 → x ≠ y := fun h he => h (congrArg Fin.val he)
    have fbit : ∀ {x y : Fin 8} {k : ℕ}, x = y → x.1.testBit k = true →
        y.1.testBit k = false → False := fun h ht hf => by rw [h, hf] at ht; cases ht
    have tbit : ∀ {x y : Fin 8} {k : ℕ}, x = y → ¬ x.1.testBit k = true →
        y.1.testBit k = true → False := fun h hn ht => hn (h ▸ ht)
    let t₁ := nxt t
    have kill12 : (a = 6 ∨ a = 7) → (b = 4 ∨ b = 5) → cyc t₁ = (i + 1, 2) → False := by
      intro ha hb hc1
      rcases hstp t₁ 1 2 hc1 with ⟨dl, hc2, e1⟩
      change stp b c a 1 2 dl at e1
      rcases e1 with ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, ⟨hnc1, hc2b, rfl⟩ | ⟨hc1b, hna0, _, rfl⟩ | ⟨hc1b, ha0, hb0, rfl⟩⟩
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · have hc45 : c = 4 ∨ c = 5 := by
          simp only [tbm, Fin.ext_iff] at hnc1 hc2b ⊢; dsimp; have := c.2; omega
        rcases hstp (nxt t₁) 2 2 hc2 with ⟨dl2, hc3, e2⟩
        change stp c a b 2 2 dl2 at e2
        rcases e2 with ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, ⟨hna1, _, _⟩ | ⟨_, _, hb1, _⟩ | ⟨_, hb0, hc0, rfl⟩⟩
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · rcases ha with h | h <;> exact tbit h hna1 (by simp [Nat.testBit])
        · rcases hb with h | h <;> exact fbit h hb1 (by simp [Nat.testBit])
        · have hb5 : b = 5 := hb.resolve_left fun h => fbit h hb0 (by simp [Nat.testBit])
          have hc5 : c = 5 := hc45.resolve_left fun h => fbit h hc0 (by simp [Nat.testBit])
          rcases ha with ha6 | ha7
          · exact no1 2 0 5 6 5 hc5 ha6 hb5 (by simp [stp, Nat.testBit]) _ hc3
          · exact ncl6 c a b h2 (Or.inr (Or.inl (Prod.ext hc5 (Prod.ext ha7 hb5))))
      · have hc2367 : c = 2 ∨ c = 3 ∨ c = 6 ∨ c = 7 := by
          simp only [tbm, Fin.ext_iff] at hc1b ⊢; dsimp; have := c.2; omega
        have ha6 : a = 6 := ha.resolve_right fun h => tbit h hna0 (by simp [Nat.testBit])
        exact ncl5 c a b h2 ⟨hc2367, ha6, by rcases hb with h | h <;> simp [h],
          fun ⟨_, h7⟩ => by
            rcases hb with h | h <;> exact ne8 (by norm_num) (h.symm.trans h7)⟩
      · have ha7 : a = 7 := ha.resolve_left fun h => fbit h ha0 (by simp [Nat.testBit])
        have hb5 : b = 5 := hb.resolve_left fun h => fbit h hb0 (by simp [Nat.testBit])
        rcases hstp (nxt t₁) 1 0 hc2 with ⟨dl2, _, e2⟩
        have hc0 : c.1.testBit 0 = true := by
          have h5 : ∀ dl', stp 5 c a 1 0 dl' → c.1.testBit 0 = true := by
            rintro dl' (⟨_, _, ⟨_, hc0', _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact hc0'
            all_goals simp [Nat.testBit] at h
          exact h5 dl2 (by change stp b c a 1 0 dl2 at e2; rwa [hb5] at e2)
        have hc37 : c = 3 ∨ c = 7 := by
          simp only [tbm, Fin.ext_iff] at hc1b hc0 ⊢; dsimp; have := c.2; omega
        rcases hc37 with hc3 | hc7
        · exact ncl4 b c a h1 ⟨by simp [hb5], hc3, by simp [ha7],
            fun ⟨h, _⟩ => ne8 (by norm_num) (hb5.symm.trans h)⟩
        · exact ncl6 b c a h1 (Or.inr (Or.inr (Prod.ext hb5 (Prod.ext hc7 ha7))))
    rcases hstp t 0 (cyc t).2 (Prod.ext (add_zero i).symm rfl) with ⟨dl0, hc1, e0⟩
    change stp a b c 0 (cyc t).2 dl0 at e0
    have hlup : ((cyc t).2).1 < dl0.2.1 := by
      have h2e : (cyc (nxt t)).2 = dl0.2 := (Prod.mk.inj hc1).2
      change ((cyc t).2).1 < ((cyc (nxt t)).2).1 at hup; rwa [h2e] at hup
    rcases e0 with ⟨hl, ha0, ⟨_, _, rfl⟩ | ⟨ha1, hna2, hb1, rfl⟩ | ⟨ha1, ha2, hb2, rfl⟩⟩ |
      ⟨hl, ha1, ⟨_, _, _, rfl⟩ | ⟨ha2, hnb01, hb2, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ |
      ⟨hl, _, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩
    any_goals (rw [hl] at hlup; simp at hlup)
    · -- `U1`: `a = 3, b ∈ {2, 3, 6, 7}, cyc t₁ = (i + 1, 1)`:
      have ha3 : a = 3 := by
        simp only [tbm, Fin.ext_iff] at ha0 ha1 hna2 ⊢; dsimp; have := a.2; omega
      have hb : b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 7 := by
        simp only [tbm, Fin.ext_iff] at hb1 ⊢; dsimp; have := b.2; omega
      have hnc0 : ¬ c.1.testBit 0 = true := fun hc0 => by
        have hc1357 : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 := by
          simp only [tbm, Fin.ext_iff] at hc0 ⊢; dsimp; have := c.2; omega
        by_cases h77 : c = 7 ∧ b = 7
        · have hc2 := step1 1 1 0 1 7 7 3 h77.2 h77.1 ha3 (by simp [stp, Nat.testBit]) _ hc1
          have hc3' := step1 0 1 2 0 3 7 7 ha3 h77.2 h77.1 (by simp [stp, Nat.testBit]) _ hc2
          exact no1 2 0 7 3 7 h77.1 ha3 h77.2 (by simp [stp, Nat.testBit]) _ hc3'
        · exact ncl4 c a b h2 ⟨hc1357, ha3, hb, h77⟩
      rcases hstp t₁ 1 1 hc1 with ⟨dl1, hc2, e1⟩
      change stp b c a 1 1 dl1 at e1
      rcases e1 with ⟨h, _⟩ |
        ⟨_, _, ⟨hnb2, _, hc1b, rfl⟩ | ⟨hb2, _, hc2b, rfl⟩ | ⟨hc0, _⟩ | ⟨_, hc0, _⟩⟩ | ⟨h, _⟩
      · exact absurd h (by simp)
      · have hb23 : b = 2 ∨ b = 3 := by
          simp only [tbm, Fin.ext_iff] at hb1 hnb2 ⊢; dsimp; have := b.2; omega
        have hc26 : c = 2 ∨ c = 6 := by
          simp only [tbm, Fin.ext_iff] at hnc0 hc1b ⊢; dsimp; have := c.2; omega
        rcases hb23 with hb2' | hb3'
        · rcases hc26 with hc2' | hc6
          · exact no1 2 1 2 3 2 hc2' ha3 hb2' (by simp [stp, Nat.testBit]) _ hc2
          · exact ncl6 b c a h1 (Or.inl (Prod.ext hb2' (Prod.ext hc6 ha3)))
        · exact ncl4 a b c h0 ⟨by simp [ha3], hb3', by rcases hc26 with h | h <;> simp [h],
            fun ⟨h, _⟩ => ne8 (by norm_num) (ha3.symm.trans h)⟩
      · have hb67 : b = 6 ∨ b = 7 := by
          simp only [tbm, Fin.ext_iff] at hb1 hb2 ⊢; dsimp; have := b.2; omega
        have hc46 : c = 4 ∨ c = 6 := by
          simp only [tbm, Fin.ext_iff] at hnc0 hc2b ⊢; dsimp; have := c.2; omega
        rcases hb67 with hb6 | hb7
        · exact ncl5 a b c h0 ⟨by simp [ha3], hb6, by rcases hc46 with h | h <;> simp [h],
            fun ⟨h, _⟩ => ne8 (by norm_num) (ha3.symm.trans h)⟩
        · rcases hc46 with hc4 | hc6
          · exact no1 2 2 4 3 7 hc4 ha3 hb7 (by simp [stp, Nat.testBit]) _ hc2
          · exact no1 2 2 6 3 7 hc6 ha3 hb7 (by simp [stp, Nat.testBit]) _ hc2
      · exact hnc0 hc0
      · exact hnc0 hc0
      · exact absurd h (by simp)
    · -- `U2`: `a = 7, b ∈ {4, 5, 6, 7}, cyc t₁ = (i + 1, 2)`:
      have ha7 : a = 7 := by
        simp only [tbm, Fin.ext_iff] at ha0 ha1 ha2 ⊢; dsimp; have := a.2; omega
      have hb : (b = 4 ∨ b = 5) ∨ b = 6 ∨ b = 7 := by
        simp only [tbm, Fin.ext_iff] at hb2 ⊢; dsimp; have := b.2; omega
      rcases hb with hb45 | hb6 | hb7
      · exact kill12 (Or.inr ha7) hb45 hc1
      · have hc01237 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 7 := by
          have hn : ∀ x : Fin 8, x = 4 ∨ x = 5 ∨ x = 6 → c ≠ x := fun x hx hcx =>
            ncl5 a b c h0 ⟨by simp [ha7], hb6,
              by rcases hx with rfl | rfl | rfl <;> simp [hcx],
              fun h77 => by
                rcases hx with rfl | rfl | rfl <;>
                  exact ne8 (by norm_num) (hcx.symm.trans h77.2)⟩
          have u4 : c.1 ≠ 4 := fun h => hn 4 (by simp) (Fin.ext h)
          have u5 : c.1 ≠ 5 := fun h => hn 5 (by simp) (Fin.ext h)
          have u6 : c.1 ≠ 6 := fun h => hn 6 (by simp) (Fin.ext h)
          simp only [Fin.ext_iff]; dsimp; have := c.2; omega
        rcases hc01237 with hc' | hc' | hc' | hc' | hc' <;>
          exact no1 1 2 6 _ 7 hb6 hc' ha7 (by simp [stp, Nat.testBit]) _ hc1
      · have hnc7 : c ≠ 7 := fun hc7 =>
          h0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha7, hb7, hc7⟩))))
        have hnc5 : c ≠ 5 := fun hc5 =>
          ncl6 c a b h2 (Or.inr (Or.inr (Prod.ext hc5 (Prod.ext ha7 hb7))))
        have hc : c = 0 ∨ c = 1 ∨ c = 4 ∨ c = 2 ∨ c = 3 ∨ c = 6 := by
          simp only [Fin.ext_iff] at hnc5 hnc7 ⊢; dsimp at hnc5 hnc7 ⊢; have := c.2; omega
        rcases hc with hc0 | hc1' | hc4 | hc2' | hc3 | hc6
        · exact no1 1 2 7 0 7 hb7 hc0 ha7 (by simp [stp, Nat.testBit]) _ hc1
        · exact no1 1 2 7 1 7 hb7 hc1' ha7 (by simp [stp, Nat.testBit]) _ hc1
        · have hc2 := step1 1 2 2 2 7 4 7 hb7 hc4 ha7 (by simp [stp, Nat.testBit]) _ hc1
          exact no1 2 2 4 7 7 hc4 ha7 hb7 (by simp [stp, Nat.testBit]) _ hc2
        · have hc2 := step1 1 2 1 0 7 2 7 hb7 hc2' ha7 (by simp [stp, Nat.testBit]) _ hc1
          exact no1 1 0 7 2 7 hb7 hc2' ha7 (by simp [stp, Nat.testBit]) _ hc2
        · have hc2 := step1 1 2 1 0 7 3 7 hb7 hc3 ha7 (by simp [stp, Nat.testBit]) _ hc1
          exact no1 1 0 7 3 7 hb7 hc3 ha7 (by simp [stp, Nat.testBit]) _ hc2
        · have hc2 := step1 1 2 1 0 7 6 7 hb7 hc6 ha7 (by simp [stp, Nat.testBit]) _ hc1
          have hc3' := step1 1 0 2 2 7 6 7 hb7 hc6 ha7 (by simp [stp, Nat.testBit]) _ hc2
          exact no1 2 2 6 7 7 hc6 ha7 hb7 (by simp [stp, Nat.testBit]) _ hc3'
    · -- `U3`: `a ∈ {6, 7}, b ∈ {4, 5, 6}, cyc t₁ = (i + 1, 2)`:
      have ha67 : a = 6 ∨ a = 7 := by
        simp only [tbm, Fin.ext_iff] at ha1 ha2 ⊢; dsimp; have := a.2; omega
      have hb456 : (b = 4 ∨ b = 5) ∨ b = 6 := by
        simp only [tbm, Fin.ext_iff] at hb2 hnb01 ⊢; dsimp; have := b.2; omega
      rcases hb456 with hb45 | hb6
      · exact kill12 ha67 hb45 hc1
      · have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ (a = 7 ∧ c = 7) := by
          have ha' : a = 2 ∨ a = 3 ∨ a = 6 ∨ a = 7 := Or.inr (Or.inr ha67)
          have h4 : c ≠ 4 := fun h => ncl5 a b c h0 ⟨ha', hb6, Or.inl h,
            fun ⟨_, h7⟩ => ne8 (by norm_num) (h.symm.trans h7)⟩
          have h5 : c ≠ 5 := fun h => ncl5 a b c h0 ⟨ha', hb6, Or.inr (Or.inl h),
            fun ⟨_, h7⟩ => ne8 (by norm_num) (h.symm.trans h7)⟩
          have h6 : c ≠ 6 := fun h => ncl5 a b c h0 ⟨ha', hb6, Or.inr (Or.inr (Or.inl h)),
            fun ⟨_, h7⟩ => ne8 (by norm_num) (h.symm.trans h7)⟩
          by_cases hc7 : c = 7
          · rcases ha67 with ha6 | ha7
            · exact absurd ⟨ha', hb6, Or.inr (Or.inr (Or.inr hc7)),
                fun ⟨h7, _⟩ => ne8 (by norm_num) (ha6.symm.trans h7)⟩ (ncl5 a b c h0)
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha7, hc7⟩)))
          · simp only [Fin.ext_iff] at h4 h5 h6 hc7 ⊢; dsimp at h4 h5 h6 hc7 ⊢; have := c.2; omega
        rcases hc with hc' | hc' | hc' | hc' | ⟨ha7, hc'⟩
        · rcases ha67 with ha' | ha' <;>
            exact no1 1 2 6 0 _ hb6 hc' ha' (by simp [stp, Nat.testBit]) _ hc1
        · rcases ha67 with ha' | ha' <;>
            exact no1 1 2 6 1 _ hb6 hc' ha' (by simp [stp, Nat.testBit]) _ hc1
        · rcases ha67 with ha6 | ha7
          · exact ncl5 c a b h2 ⟨by simp [hc'], ha6, by simp [hb6],
              fun ⟨h, _⟩ => ne8 (by norm_num) (hc'.symm.trans h)⟩
          · exact no1 1 2 6 2 7 hb6 hc' ha7 (by simp [stp, Nat.testBit]) _ hc1
        · rcases ha67 with ha6 | ha7
          · exact ncl5 c a b h2 ⟨by simp [hc'], ha6, by simp [hb6],
              fun ⟨h, _⟩ => ne8 (by norm_num) (hc'.symm.trans h)⟩
          · exact no1 1 2 6 3 7 hb6 hc' ha7 (by simp [stp, Nat.testBit]) _ hc1
        · exact no1 1 2 6 7 7 hb6 hc' ha7 (by simp [stp, Nat.testBit]) _ hc1

private lemma t33_good_card
    (hiff : ∀ S : Finset (Fin 3 × Fin 3), CoParetoAcyclic 3 3 (by omega) S ↔
      ¬ t33Bad (compMaskEquiv 3 3 S 0, compMaskEquiv 3 3 S 1, compMaskEquiv 3 3 S 2)) :
    (@Finset.filter (Finset (Fin 3 × Fin 3)) (fun S => CoParetoAcyclic 3 3 (by omega) S)
      (fun _ => Classical.propDecidable _) Finset.univ).card = 412 := by
  let cl4 := t33Cl4; let cl5 := t33Cl5; let cl6 := t33Cl6; let bad3 := t33Bad
  have hrot_add : ∀ r₁ r₂ : Fin 3, ∀ p, rot3 r₁ (rot3 r₂ p) = rot3 (r₁ + r₂) p := by
    intro r₁ r₂ ⟨a, b, c⟩; fin_cases r₁ <;> fin_cases r₂ <;> rfl
  let T3 := Fin 8 × Fin 8 × Fin 8
  have hrot_inv : ∀ (r : Fin 3) (q : T3), rot3 (-r) (rot3 r q) = q := by
    intro r ⟨a, b, c⟩; fin_cases r <;> rfl
  let rotSet : Finset T3 → Finset T3 := fun A =>
    (Finset.univ ×ˢ A).image fun rp : Fin 3 × T3 => rot3 rp.1 rp.2
  have hrot_card : ∀ (A : Finset T3),
      (∀ r₁ r₂ : Fin 3, ∀ p₁ ∈ A, ∀ p₂ ∈ A, rot3 r₁ p₁ = rot3 r₂ p₂ → r₁ = r₂ ∧ p₁ = p₂) →
      (rotSet A).card = 3 * A.card := fun A hinj => by
    rw [Finset.card_image_of_injOn fun ⟨r₁, p₁⟩ h1 ⟨r₂, p₂⟩ h2 heq => by
      rcases hinj r₁ r₂ p₁ (Finset.mem_product.mp h1).2 p₂ (Finset.mem_product.mp h2).2 heq
        with ⟨rfl, rfl⟩; rfl, Finset.card_product]; simp
  let D1 : Finset T3 := ({1, 5} : Finset (Fin 8)) ×ˢ (({1, 5} : Finset (Fin 8)) ×ˢ {1, 5})
  let D2 : Finset T3 :=
    (({4, 5} : Finset (Fin 8)) ×ˢ (({4, 5} : Finset (Fin 8)) ×ˢ {4, 5})).erase (5, 5, 5)
  let D3 : Finset T3 := {(2, 2, 2), (7, 7, 7)}
  let A4 : Finset T3 :=
    (({1, 2, 5, 6, 7} : Finset (Fin 8)).image fun x => (x, (3 : Fin 8), (3 : Fin 8))) ∪
    (((({1, 5, 7} : Finset (Fin 8)) ×ˢ ({2, 6, 7} : Finset (Fin 8))).erase (7, 7)).image
      fun xz => (xz.1, (3 : Fin 8), xz.2))
  let D4 : Finset T3 := insert (3, 3, 3) (rotSet A4)
  let A5 : Finset T3 :=
    (({2, 3, 4, 5, 7} : Finset (Fin 8)).image fun x => (x, (6 : Fin 8), (6 : Fin 8))) ∪
    (({(2, 4), (2, 5), (2, 7), (3, 4), (7, 4), (7, 5)} : Finset (Fin 8 × Fin 8)).image
      fun xz => (xz.1, (6 : Fin 8), xz.2))
  let D5 : Finset T3 := insert (6, 6, 6) (rotSet A5)
  let A6 : Finset T3 := {(2, 6, 3), (5, 7, 5), (5, 7, 7)}
  let D6 : Finset T3 := rotSet A6
  have hA4_card : A4.card = 13 := by
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1,
      Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2,
      Finset.card_erase_of_mem (by simp), Finset.card_product]
    · simp
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_product, Prod.exists] at h1 h2
      rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨a, b, ⟨_, _, hb⟩, h⟩
      have hb3 : b = 3 := (Prod.mk.inj (Prod.mk.inj h).2).2
      subst hb3; simp at hb
  have hrot_13 : ∀ (s : Fin 8) (A : Finset T3),
      (∀ p ∈ A, p.1 ≠ s ∧ p.2.1 = s) →
      (s, s, s) ∉ rotSet A ∧
        (∀ r₁ r₂ : Fin 3, ∀ p₁ ∈ A, ∀ p₂ ∈ A, rot3 r₁ p₁ = rot3 r₂ p₂ → r₁ = r₂ ∧ p₁ = p₂) := by
    intro s A hm; refine ⟨fun h => ?_, fun r₁ r₂ ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq => ?_⟩
    · simp only [rotSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at h
      rcases h with ⟨⟨r, a, b, c⟩, hp, hr⟩; rcases hm _ hp with ⟨ha, _⟩
      fin_cases r <;> (dsimp [rot3] at hr; simp_all)
    · rcases hm _ h1 with ⟨ha1, hb1⟩; rcases hm _ h2 with ⟨ha2, hb2⟩
      subst hb1; subst hb2
      fin_cases r₁ <;> fin_cases r₂ <;> (dsimp [rot3] at heq; simp_all)
  have hD4_card : D4.card = 40 := by
    have h13 := hrot_13 3 A4 fun p hp => by
      simp only [A4, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_product] at hp
      rcases hp with ⟨x, hx, rfl⟩ | ⟨⟨a, b⟩, ⟨_, ha, _⟩, rfl⟩
      · exact ⟨by rintro rfl; simp at hx, rfl⟩
      · exact ⟨by rintro rfl; simp at ha, rfl⟩
    rw [Finset.card_insert_of_notMem h13.1, hrot_card A4 h13.2, hA4_card]
  have hA5_card : A5.card = 11 := by
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1,
      Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2]
    · have hl : ({2, 3, 4, 5, 7} : Finset (Fin 8)).card = 5 := by simp
      have hr : ({(2, 4), (2, 5), (2, 7), (3, 4), (7, 4), (7, 5)} :
          Finset (Fin 8 × Fin 8)).card = 6 := by
        have hvi := Finset.card_image_of_injective
          ({(2, 4), (2, 5), (2, 7), (3, 4), (7, 4), (7, 5)} : Finset (Fin 8 × Fin 8))
          (f := fun q : Fin 8 × Fin 8 => q.1.1 * 8 + q.2.1)
          (fun p₁ p₂ h => by
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
            have hv : a₁.1 * 8 + b₁.1 = a₂.1 * 8 + b₂.1 := h
            have hb1 : b₁.1 < 8 := b₁.2; have hb2 : b₂.1 < 8 := b₂.2
            have ha : a₁.1 = a₂.1 := by omega
            have hb : b₁.1 = b₂.1 := by omega
            exact Prod.ext (Fin.ext ha) (Fin.ext hb))
        rw [← hvi]; simp
      rw [hl, hr]
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image, Prod.exists] at h1 h2
      rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨a, b, hb, h⟩
      have hb6 : b = 6 := (Prod.mk.inj (Prod.mk.inj h).2).2
      subst hb6; simp at hb
  have hD5_card : D5.card = 34 := by
    have h13 := hrot_13 6 A5 fun p hp => by
      simp only [A5, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨x, hx, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩
      · exact ⟨by rintro rfl; simp at hx, rfl⟩
      · refine ⟨?_, rfl⟩
        rintro rfl
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by simp)
    rw [Finset.card_insert_of_notMem h13.1, hrot_card A5 h13.2, hA5_card]
  have hD6_card : D6.card = 9 := by
    have h13 : ∀ r₁ r₂ : Fin 3, ∀ p₁ ∈ A6, ∀ p₂ ∈ A6,
        rot3 r₁ p₁ = rot3 r₂ p₂ → r₁ = r₂ ∧ p₁ = p₂ := by
      intro r₁ r₂ p₁ h1 p₂ h2 heq
      have hpos : ∀ q ∈ A6, (q.1 = 2 ∨ q.1 = 5) ∧ (q.2.1 = 6 ∨ q.2.1 = 7) := by
        intro q hq; simp only [A6, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp
      have m1 := hpos _ h1; have m2 := hpos _ h2
      have hne12 : ∀ a b, (a = (2 : Fin 8) ∨ a = 5) → (b = 6 ∨ b = 7) → a ≠ b := by
        rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      have hr : r₁ = r₂ := by
        rcases p₁ with ⟨a₁, b₁, c₁⟩; rcases p₂ with ⟨a₂, b₂, c₂⟩
        fin_cases r₁ <;> fin_cases r₂
        · rfl
        · exact absurd (Prod.mk.inj heq).1 (hne12 _ _ m1.1 m2.2)
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1.symm (hne12 _ _ m2.1 m1.2)
        · exact absurd (Prod.mk.inj heq).1.symm (hne12 _ _ m2.1 m1.2)
        · rfl
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (hne12 _ _ m1.1 m2.2)
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1 (hne12 _ _ m1.1 m2.2)
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2.symm (hne12 _ _ m2.1 m1.2)
        · rfl
      subst hr; refine ⟨rfl, ?_⟩
      have := congrArg (rot3 (-r₁)) heq; rwa [hrot_inv, hrot_inv] at this
    rw [hrot_card A6 h13]
    have hA6 : A6.card = 3 := by
      dsimp only [A6]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> exact absurd (congrArg (fun q : T3 => q.1.1) h) (by norm_num)),
        Finset.card_insert_of_notMem (by
          rw [Finset.mem_singleton]
          exact fun h => absurd (congrArg (fun q : T3 => q.2.2.1) h) (by norm_num)),
        Finset.card_singleton]
    rw [hA6]
  have hmem_rot : ∀ (A : Finset T3) (p : T3), p ∈ rotSet A ↔ ∃ r : Fin 3, rot3 r p ∈ A := by
    intro A p; simp only [rotSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Prod.exists]
    refine ⟨fun ⟨r, q, hq, heq⟩ => ⟨-r, by rwa [← heq, hrot_inv]⟩,
      fun ⟨r, hr⟩ => ⟨-r, rot3 r p, hr, hrot_inv r p⟩⟩
  have hD4_iff : ∀ p : T3, p ∈ D4 ↔ ∃ r : Fin 3, cl4 (rot3 r p) := fun p => by
    simp only [D4, Finset.mem_insert, hmem_rot]
    refine ⟨fun h => ?_, fun ⟨r, hr⟩ => ?_⟩
    · rcases h with rfl | ⟨r, hr⟩
      · exact ⟨0, by simp [rot3, cl4, t33Cl4]⟩
      · simp only [A4, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hr
        rcases hr with ⟨x, hx, heq⟩ | ⟨a, b, ⟨hne, ha, hb⟩, heq⟩
        · rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨1 + r, by
              rw [← hrot_add, ← heq]; dsimp only [rot3]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨1 + r, by
              rw [← hrot_add, ← heq]; dsimp only [rot3]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨_, h⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
        · refine ⟨r, ?_⟩
          rw [← heq]; exact ⟨by rcases ha with rfl | rfl | rfl <;> simp, rfl,
            by rcases hb with rfl | rfl | rfl <;> simp, fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)⟩
    · generalize hq : rot3 r p = q at hr
      rcases q with ⟨x, y, z⟩
      rcases hr with ⟨hx, rfl, hz, hn⟩
      by_cases hx3 : x = 3
      · subst hx3; by_cases hz3 : z = 3
        · subst hz3; refine Or.inl ?_
          have := congrArg (rot3 (-r)) hq; rw [hrot_inv] at this; fin_cases r <;> exact this
        · refine Or.inr ⟨2 + r, ?_⟩; rw [← hrot_add, hq]
          simp only [rot3, A4, Finset.mem_union, Finset.mem_image]
          refine Or.inl ⟨z, ?_, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hz with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl (by assumption) | simp
      · by_cases hz3 : z = 3
        · subst hz3; refine Or.inr ⟨r, ?_⟩
          rw [hq]; simp only [A4, Finset.mem_union, Finset.mem_image]
          refine Or.inl ⟨x, ?_, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl (by assumption) | simp
        · refine Or.inr ⟨r, ?_⟩
          rw [hq]; simp only [A4, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
            Finset.mem_product, Prod.exists]
          exact Or.inr ⟨x, z, ⟨fun h => hn ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩,
            by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hx with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl (by assumption) | simp,
            by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hz with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl (by assumption) | simp⟩, rfl⟩
  have hD5_iff : ∀ p : T3, p ∈ D5 ↔ (∃ r : Fin 3, cl5 (rot3 r p)) ∧ p ∉ D4 := fun p => by
    have hno4 : ∀ q ∈ D5, q ∉ D4 := by
      intro q hq h4; rw [hD4_iff] at h4; rcases h4 with ⟨s, hs⟩
      simp only [D5, Finset.mem_insert, hmem_rot] at hq
      rcases hq with rfl | ⟨r, hr⟩
      · fin_cases s <;> simp [rot3, cl4, t33Cl4] at hs
      · have hsr : rot3 s q = rot3 (s + -r) (rot3 r q) := by rw [hrot_add]; simp
        rw [hsr] at hs; generalize s + -r = u at hs; generalize rot3 r q = t at hr hs
        simp only [A5, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton, Prod.exists] at hr
        rcases hr with ⟨x, hx, rfl⟩ | ⟨a, b, hab, rfl⟩
        · have hn6 : ¬ (6 : Fin 8) = 3 := fun h => absurd (congrArg Fin.val h) (by norm_num)
          have hn6' : ¬ ((6 : Fin 8) = 1 ∨ (6 : Fin 8) = 3 ∨ (6 : Fin 8) = 5 ∨ (6 : Fin 8) = 7) :=
            by rintro (h | h | h | h) <;> exact absurd (congrArg Fin.val h) (by norm_num)
          fin_cases u
          · exact hn6 hs.2.1
          · exact hn6 hs.2.1
          · exact hn6' hs.1
        · fin_cases u <;> rcases hab with h | h | h | h | h | h <;>
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp [rot3, cl4, t33Cl4] at hs
    refine ⟨fun h => ⟨?_, hno4 p h⟩, fun ⟨⟨r, hr⟩, hn4⟩ => ?_⟩
    · simp only [D5, Finset.mem_insert, hmem_rot] at h
      rcases h with rfl | ⟨r, hr⟩
      · exact ⟨0, by simp [rot3, cl5, t33Cl5]⟩
      · simp only [A5, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton, Prod.exists] at hr
        rcases hr with ⟨x, hx, heq⟩ | ⟨a, b, hab, heq⟩
        · rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨1 + r, by
              rw [← hrot_add, ← heq]; dsimp only [rot3]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨1 + r, by
              rw [← hrot_add, ← heq]; dsimp only [rot3]; exact ⟨by simp, rfl, by simp,
              fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
          · exact ⟨r, by rw [← heq]; exact ⟨by simp, rfl, by simp,
              fun ⟨_, h⟩ => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
        · exact ⟨r, by rw [← heq]; rcases hab with h | h | h | h | h | h <;>
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp [cl5, t33Cl5]⟩
    · simp only [D5, Finset.mem_insert, hmem_rot]
      generalize hq : rot3 r p = q at hr; rcases q with ⟨x, y, z⟩
      rcases hr with ⟨hx, rfl, hz, hn⟩
      by_cases hx6 : x = 6
      · subst hx6; by_cases hz6 : z = 6
        · subst hz6; refine Or.inl ?_
          have := congrArg (rot3 (-r)) hq; rw [hrot_inv] at this; fin_cases r <;> exact this
        · refine Or.inr ⟨2 + r, ?_⟩; rw [← hrot_add, hq]
          simp only [rot3, A5, Finset.mem_union, Finset.mem_image]
          refine Or.inl ⟨z, ?_, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hz with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl (by assumption) | simp
      · by_cases hz6 : z = 6
        · subst hz6; refine Or.inr ⟨r, ?_⟩; rw [hq]
          simp only [A5, Finset.mem_union, Finset.mem_image]
          refine Or.inl ⟨x, ?_, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl (by assumption) | simp
        · have hnot357 : ¬ (x = 3 ∧ (z = 5 ∨ z = 7)) := fun ⟨h1, h2⟩ =>
            hn4 ((hD4_iff p).mpr ⟨2 + r, by
              rw [← hrot_add, hq]; subst h1
              rcases h2 with rfl | rfl <;> simp [rot3, cl4, t33Cl4]⟩)
          refine Or.inr ⟨r, ?_⟩
          rw [hq]; simp only [A5, Finset.mem_union, Finset.mem_image]
          refine Or.inr ⟨(x, z), ?_, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> first
            | exact absurd rfl hx6 | exact absurd rfl hz6 | exact absurd ⟨rfl, rfl⟩ hn
            | exact absurd ⟨rfl, Or.inl rfl⟩ hnot357 | exact absurd ⟨rfl, Or.inr rfl⟩ hnot357
            | simp
  have hD6_iff : ∀ p : T3, p ∈ D6 ↔ ∃ r : Fin 3, cl6 (rot3 r p) := fun p => by
    simp [D6, hmem_rot, A6, cl6, t33Cl6]
  classical
  have hbad_eq : (Finset.univ.filter bad3) = D1 ∪ D2 ∪ D3 ∪ D4 ∪ D5 ∪ D6 := by
    ext p; rcases p with ⟨a, b, c⟩
    have hm1 : (a, b, c) ∈ D1 ↔ (a = 1 ∨ a = 5) ∧ (b = 1 ∨ b = 5) ∧ (c = 1 ∨ c = 5) := by
      rw [Finset.mem_product, Finset.mem_product]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hm2 : (a, b, c) ∈ D2 ↔ ¬ (a = 5 ∧ b = 5 ∧ c = 5) ∧
        (a = 4 ∨ a = 5) ∧ (b = 4 ∨ b = 5) ∧ (c = 4 ∨ c = 5) := by
      rw [Finset.mem_erase, Finset.mem_product, Finset.mem_product]
      simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.mk.injEq]
    have hm3' : (a, b, c) ∈ D3 ↔ (a = 2 ∧ b = 2 ∧ c = 2) ∨ (a = 7 ∧ b = 7 ∧ c = 7) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; simp only [Prod.mk.injEq]
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    simp only [Finset.mem_union, hm1, hm2, hm3', hD4_iff, hD5_iff, hD6_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h1 | h2 | h2' | h7 | h4 | h5 | h6
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · by_cases h5 : a = 5 ∧ b = 5 ∧ c = 5
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨Or.inr h5.1, Or.inr h5.2.1, Or.inr h5.2.2⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h5, h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr h7))))
      · exact Or.inl (Or.inl (Or.inr h4))
      · by_cases hd4 : (a, b, c) ∈ D4
        · exact Or.inl (Or.inl (Or.inr ((hD4_iff _).mp hd4)))
        · exact Or.inl (Or.inr ⟨h5, fun h4 => hd4 ((hD4_iff _).mpr h4)⟩)
      · exact Or.inr h6
    · rcases h with ((((h1 | ⟨_, h2⟩) | (h2' | h7)) | h4) | ⟨h5, _⟩) | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
  have hf8 : ∀ {x y : Fin 8}, x.1 ≠ y.1 → x ≠ y := fun h he => h (congrArg Fin.val he)
  have h145 : ∀ {x : Fin 8}, x = 1 ∨ x = 4 ∨ x = 5 → x.1 = 1 ∨ x.1 = 4 ∨ x.1 = 5 := by
    rintro _ (rfl | rfl | rfl) <;> simp
  have hno_123 : ∀ p : T3, p ∈ D1 ∪ D2 ∪ D3 → p ∉ D4 ∧ p ∉ D5 ∧ p ∉ D6 := by
    rintro ⟨a, b, c⟩ hp
    have hv : ((a.1 = 1 ∨ a.1 = 4 ∨ a.1 = 5) ∧ (b.1 = 1 ∨ b.1 = 4 ∨ b.1 = 5) ∧
        (c.1 = 1 ∨ c.1 = 4 ∨ c.1 = 5)) ∨ (a = 2 ∧ b = 2 ∧ c = 2) ∨ (a = 7 ∧ b = 7 ∧ c = 7) := by
      rcases Finset.mem_union.mp hp with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_product.mp h1 with ⟨u1, u23⟩
          rcases Finset.mem_product.mp u23 with ⟨u2, u3⟩
          have g1 : ∀ {x : Fin 8}, x ∈ ({1, 5} : Finset (Fin 8)) → x.1 = 1 ∨ x.1 = 4 ∨ x.1 = 5 :=
            fun hx => h145 ((by simpa using hx : _ ∨ _).imp_right Or.inr)
          exact Or.inl ⟨g1 u1, g1 u2, g1 u3⟩
        · rcases Finset.mem_product.mp (Finset.mem_erase.mp h2).2 with ⟨u1, u23⟩
          rcases Finset.mem_product.mp u23 with ⟨u2, u3⟩
          have g2 : ∀ {x : Fin 8}, x ∈ ({4, 5} : Finset (Fin 8)) → x.1 = 1 ∨ x.1 = 4 ∨ x.1 = 5 :=
            fun hx => h145 (Or.inr (by simpa using hx))
          exact Or.inl ⟨g2 u1, g2 u2, g2 u3⟩
      · rcases Finset.mem_insert.mp h3 with h | h
        · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · rcases Prod.mk.inj (Finset.mem_singleton.mp h) with ⟨rfl, h'⟩
          rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    have not367 : ∀ {y : Fin 8}, y.1 = 1 ∨ y.1 = 4 ∨ y.1 = 5 →
        y ≠ 3 ∧ y ≠ 6 ∧ y ≠ 7 := fun hy =>
      ⟨fun h => by rw [h] at hy; simp at hy, fun h => by rw [h] at hy; simp at hy,
       fun h => by rw [h] at hy; simp at hy⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases (hD4_iff _).mp h with ⟨r, hr⟩
      rcases hv with ⟨ha, hb, hc⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · fin_cases r <;> first
          | exact (not367 hb).1 hr.2.1 | exact (not367 hc).1 hr.2.1 | exact (not367 ha).1 hr.2.1
      · fin_cases r <;> exact hf8 (by norm_num) hr.2.1
      · fin_cases r <;> exact hf8 (by norm_num) hr.2.1
    · rcases ((hD5_iff _).mp h).1 with ⟨r, hr⟩
      rcases hv with ⟨ha, hb, hc⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · fin_cases r <;> first
          | exact (not367 hb).2.1 hr.2.1 | exact (not367 hc).2.1 hr.2.1
          | exact (not367 ha).2.1 hr.2.1
      · fin_cases r <;> exact hf8 (by norm_num) hr.2.1
      · fin_cases r <;> exact hf8 (by norm_num) hr.2.1
    · rcases (hD6_iff _).mp h with ⟨r, hr⟩
      have hm6 : ∀ q : T3, cl6 q → q.2.1 = 6 ∨ q.2.1 = 7 := by
        rintro _ (rfl | rfl | rfl) <;> simp
      rcases hv with ⟨ha, hb, hc⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · fin_cases r <;> rcases hm6 _ hr with h6 | h7 <;> first
          | exact (not367 hb).2.1 h6 | exact (not367 hb).2.2 h7
          | exact (not367 hc).2.1 h6 | exact (not367 hc).2.2 h7
          | exact (not367 ha).2.1 h6 | exact (not367 ha).2.2 h7
      · have hne2 : ∀ {y : Fin 8}, y = 6 ∨ y = 7 → (2 : Fin 8) ≠ y := by
          rintro _ (rfl | rfl) <;> exact hf8 (by norm_num)
        fin_cases r <;> exact hne2 (hm6 _ hr) rfl
      · have hne7 : ∀ q : T3, cl6 q → q.1 ≠ 7 := by
          rintro _ (rfl | rfl | rfl) <;> exact hf8 (by norm_num)
        fin_cases r <;> exact hne7 _ hr rfl
  have hpair : ∀ {x y : Fin 8}, x.1 ≠ y.1 → ({x, y} : Finset (Fin 8)).card = 2 := fun h => by
    rw [Finset.card_insert_of_notMem (by simpa using hf8 h), Finset.card_singleton]
  have hbad_card : (Finset.univ.filter bad3).card = 100 := by
    rw [hbad_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · have c1 : D1.card = 8 := by
        rw [Finset.card_product, Finset.card_product, hpair (by norm_num)]
      have c2 : D2.card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_product.mpr
            ⟨by simp, Finset.mem_product.mpr ⟨by simp, by simp⟩⟩),
          Finset.card_product, Finset.card_product,
          hpair (by norm_num)]
      have c3 : D3.card = 2 := by
        rw [Finset.card_insert_of_notMem (by
          rw [Finset.mem_singleton]; exact fun h => hf8 (by norm_num) (Prod.mk.inj h).1),
          Finset.card_singleton]
      omega
    · rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
      rcases Finset.mem_erase.mp h2 with ⟨hne, h2'⟩
      rcases Finset.mem_product.mp h1 with ⟨u1, u23⟩
      rcases Finset.mem_product.mp u23 with ⟨u2, u3⟩
      rcases Finset.mem_product.mp h2' with ⟨v1, v23⟩
      rcases Finset.mem_product.mp v23 with ⟨v2, v3⟩
      have e5 : ∀ {x : Fin 8}, x ∈ ({1, 5} : Finset (Fin 8)) → x ∈ ({4, 5} : Finset (Fin 8)) →
          x = 5 := fun {x} hu hv => by
        rcases (by simpa using hu : x = 1 ∨ x = 5) with rfl | rfl
        · rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hv : _ ∨
          _) with h | h <;>
            exact absurd h (hf8 (by norm_num))
        · rfl
      exact hne (Prod.ext (e5 u1 v1) (Prod.ext (e5 u2 v2) (e5 u3 v3)))
    · rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h12 h3
      have ha : a.1 = 1 ∨ a.1 = 4 ∨ a.1 = 5 := by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h145 ((by simpa using (Finset.mem_product.mp h1).1 : _ ∨ _).imp_right Or.inr)
        · exact h145 (Or.inr (by simpa using (Finset.mem_product.mp (Finset.mem_erase.mp h2).2).1))
      simp only [D3, Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp at ha
    · rw [Finset.disjoint_left]; exact fun p h1 h2 => (hno_123 p h1).1 h2
    · rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h1 with h123 | h4
      · exact (hno_123 p h123).2.1 h2
      · exact ((hD5_iff p).mp h2).2 h4
    · rw [Finset.disjoint_left]; intro p h1 h6
      rcases (hD6_iff p).mp h6 with ⟨r, hr⟩
      rcases Finset.mem_union.mp h1 with h1234 | h5
      · rcases Finset.mem_union.mp h1234 with h123 | h4
        · exact (hno_123 p h123).2.2 h6
        · rcases (hD4_iff p).mp h4 with ⟨s, hs⟩
          have hsr : rot3 s p = rot3 (s + -r) (rot3 r p) := by rw [hrot_add]; simp
          rw [hsr] at hs; generalize s + -r = u at hs
          fin_cases u <;> rcases hr with h | h | h <;> rw [h] at hs <;>
            simp [rot3, cl4, t33Cl4] at hs
      · rcases ((hD5_iff p).mp h5).1 with ⟨s, hs⟩
        have hsr : rot3 s p = rot3 (s + -r) (rot3 r p) := by rw [hrot_add]; simp
        rw [hsr] at hs; generalize s + -r = u at hs
        fin_cases u <;> rcases hr with h | h | h <;> rw [h] at hs <;> simp [rot3, cl5, t33Cl5] at hs
  let eq3 : Finset (Fin 3 × Fin 3) ≃ T3 :=
    (compMaskEquiv 3 3).trans
      { toFun := fun w => (w 0, w 1, w 2), invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun w => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  have hcard_eq : (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
      CoParetoAcyclic 3 3 (by omega) S).card = (Finset.univ.filter fun p => ¬ bad3 p).card :=
    Finset.card_bij (fun S _ => eq3 S)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hS ⊢; exact hS)
      (fun _ _ _ _ h => eq3.injective h)
      (fun p hp => ⟨eq3.symm p, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hp ⊢
        simpa [eq3] using hp, eq3.apply_symm_apply p⟩)
  have hsum : (Finset.univ.filter bad3).card +
      (Finset.univ.filter fun p : T3 => ¬ bad3 p).card = (Finset.univ : Finset T3).card :=
    Finset.card_filter_add_card_filter_not bad3
  have huniv : (Finset.univ : Finset T3).card = 512 := by simp [T3]
  rw [hbad_card, huniv] at hsum
  exact hcard_eq.trans (Nat.add_left_cancel (hsum.trans (show 512 = 100 + 412 by norm_num)))

/-- Sporadic pair `(e, h) = (3, 3)`: great (not unimodularly great) with `412` basic NCRs. -/
lemma tube_threeThree_classify :
    (∀ S : Finset (Fin 3 × Fin 3),
      (1 - tubeTransfer 3 3 (by omega) S).det = 1 ↔ CoParetoAcyclic 3 3 (by omega) S) ∧
    (∃ S : Finset (Fin 3 × Fin 3), (1 - tubeTransfer 3 3 (by omega) S).det = -1) ∧
    (@Finset.filter (Finset (Fin 3 × Fin 3))
      (fun S => CoParetoAcyclic 3 3 (by omega) S)
      (fun _ => Classical.propDecidable _) Finset.univ).card = 412 := by
  classical
  let cl4 := t33Cl4; let cl5 := t33Cl5; let cl6 := t33Cl6; let bad3 := t33Bad; let det3 := t33Det
  have hbad_det := t33_bad_det; have hgood_ac := t33_good_ac
  have hrot_add : ∀ r₁ r₂ : Fin 3, ∀ p, rot3 r₁ (rot3 r₂ p) = rot3 (r₁ + r₂) p := by
    intro r₁ r₂ ⟨a, b, c⟩; fin_cases r₁ <;> fin_cases r₂ <;> rfl
  have hP : ∀ S : Finset (Fin 3 × Fin 3), (1 - tubeTransfer 3 3 (by omega) S).det =
      det3 (compMaskEquiv 3 3 S 0, compMaskEquiv 3 3 S 1, compMaskEquiv 3 3 S 2) := fun S => by
    simp [tubeTransfer, transferPrefix, compMaskEquiv_testBit, sliceTransfer_eq_g3Mat,
      det3, t33Det]
  have hiff : ∀ S : Finset (Fin 3 × Fin 3), CoParetoAcyclic 3 3 (by omega) S ↔
      ¬ bad3 (compMaskEquiv 3 3 S 0, compMaskEquiv 3 3 S 1, compMaskEquiv 3 3 S 2) := fun S =>
    ⟨fun hac hb => hbad_det _ hb
      ((hP S).symm.trans (coParetoAcyclic_det_eq_one (by omega) (by omega) hac)), hgood_ac S⟩
  -- Explicit `det = -1` witness: mask `(3, 6, 5)`, i.e. `S = {(0, 2), (1, 0), (2, 1)}`.
  have hwit : ∃ S : Finset (Fin 3 × Fin 3), (1 - tubeTransfer 3 3 (by omega) S).det = -1 := by
    let w₀ : Fin 3 → Fin 8 := fun i => match i with | 0 => 3 | 1 => 6 | 2 => 5
    refine ⟨(compMaskEquiv 3 3).symm w₀, ?_⟩
    rw [hP, (compMaskEquiv 3 3).apply_symm_apply]
    change (1 - g3Mat 5 * (g3Mat 6 * g3Mat 3)).det = -1
    simp [g3Mat, Matrix.det_fin_three]
  refine ⟨fun S => ⟨fun hd => (hiff S).mpr fun hb => hbad_det _ hb ((hP S).symm.trans hd),
      coParetoAcyclic_det_eq_one (by omega) (by omega)⟩, hwit, ?_⟩
  exact t33_good_card hiff

/-- Master sharp classification of great `SplitStableTube K A e h` algebras (`e ≥ 1, h ≥ 1`). -/
lemma SplitStableTube.isGreatAlgebra_classification {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (T : SplitStableTube K A e h) :
    IsGreatAlgebra K A ↔ e = 1 ∨ h ≤ 2 ∨ (e = 2 ∧ h = 3) ∨ (e = 3 ∧ h = 3) := by
  rw [T.isGreatAlgebra_iff]
  refine ⟨fun hall => by
      by_contra hout
      rcases tube_notGreat_of_outside T.he T.hh hout with ⟨S, hd, hnac⟩
      exact hnac (hall S hd),
    fun hgood => ?_⟩
  have hcases : e = 1 ∨ h = 1 ∨ h = 2 ∨ (e = 2 ∧ h = 3) ∨ (e = 3 ∧ h = 3) := by
    have := T.hh; omega
  rcases hcases with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tube_rankOne_great.1
  · exact (tube_heightOne_classify T.he).1
  · exact fun S hd => ((tube_heightTwo_classify_and_spectrum T.he).1 S).mp hd
  · exact fun S hd => (tube_twoThree_classify.1 S).mp hd
  · exact fun S hd => (tube_threeThree_classify.1 S).mp hd

/-- Master sharp classification of unimodularly great `SplitStableTube K A e h` algebras:
identical to great EXCEPT `(e, h) = (3, 3)` drops out (since `det = -1` occurs there). -/
lemma SplitStableTube.isUnimodularGreatAlgebra_classification {K A : Type u} [Field K]
    [Ring A] [Algebra K A] {e h : ℕ} (T : SplitStableTube K A e h) :
    IsUnimodularGreatAlgebra K A ↔ e = 1 ∨ h ≤ 2 ∨ (e = 2 ∧ h = 3) := by
  rw [T.isUnimodularGreatAlgebra_iff]
  refine ⟨fun ⟨hgr, hno⟩ => ?_, fun hgood => ?_⟩
  · have hg := (T.isGreatAlgebra_classification).mp (T.isGreatAlgebra_iff.mpr hgr)
    rcases hg with h | h | h | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rcases tube_threeThree_classify.2.1 with ⟨S, hm1⟩; exact absurd hm1 (hno S)
  · have hcases : e = 1 ∨ h = 1 ∨ h = 2 ∨ (e = 2 ∧ h = 3) := by have := T.hh; omega
    rcases hcases with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact tube_rankOne_great
    · exact ⟨(tube_heightOne_classify T.he).1, (tube_heightOne_classify T.he).2.1⟩
    · rcases tube_heightTwo_classify_and_spectrum T.he with ⟨h1, _, _, _, _, hoth⟩
      refine ⟨fun S hd => (h1 S).mp hd, fun S hm1 => ?_⟩
      have h0 : ((Finset.univ.filter fun S' : Finset (Fin e × Fin 2) =>
          (1 - tubeTransfer e 2 T.he S').det = -1).card : ℤ) = 0 :=
        hoth (-1) (by omega) (by omega) (by omega) (by omega)
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      exact h0 S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hm1⟩)
    · exact ⟨fun S hd => (tube_twoThree_classify.1 S).mp hd, tube_twoThree_classify.2.1⟩

end Mathoverflow345357
