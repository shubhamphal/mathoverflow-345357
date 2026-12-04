module

public import Mathoverflow345357.DefsAndCartan
import Mathoverflow345357.BrauerTreeKrause
import Mathoverflow345357.BrauerTreeStructure
import Mathoverflow345357.CyclicNakayama
import Mathoverflow345357.MeshTubeEngine
import Mathoverflow345357.StableTubeClassification

/-!
# MathOverflow 345357: On NCR for finite dimensional algebras

Complete resolution of Question 1 (affirmatively) and Question 2 (negatively) of
MathOverflow 345357, asked by Mare on November 6, 2019, over every field `K` (of
arbitrary characteristic). Assembles the split stable tube of an arbitrary ribbon Brauer
tree algebra `BrauerTreeAlgebra K T`, constructs explicit star and line Brauer tree
families and sharp dimension thresholds (Section 7E), and derives the complete
classifications of great and unimodular-great connected self-injective cyclic Nakayama
algebras and Brauer tree algebras (Section 8).
-/

@[expose] public section

namespace Mathoverflow345357

universe u

private abbrev btTubeObj (K : Type u) [Field K] (T : BrauerTree) :
    Fin T.numEdges ⊕ (Fin T.numEdges × Fin (T.mult * T.numEdges)) → Type u
  | Sum.inl j => btProj K T j
  | Sum.inr u => btStrSpace K (btW T u.1 u.2)

private noncomputable def btCastStr (K : Type u) [Field K] (T : BrauerTree)
    {s₁ s₂ : BTStr T} (h₁ : btValid T s₁) (h₂ : btValid T s₂) (heq : s₁ = s₂) :
    let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
    btStrSpace K s₁ ≃ₗ[BrauerTreeAlgebra K T] btStrSpace K s₂ :=
  heq ▸ (let _ := btStrModInst K T _ h₁; LinearEquiv.refl (BrauerTreeAlgebra K T) _)

private noncomputable abbrev btTubeAG (K : Type u) [Field K] (T : BrauerTree) :
    ∀ x, AddCommGroup (btTubeObj K T x)
  | Sum.inl j => Submodule.addCommGroup (leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j))
  | Sum.inr _ => Pi.addCommGroup

private noncomputable abbrev btTubeMK (K : Type u) [Field K] (T : BrauerTree) :
    ∀ x, @Module K (btTubeObj K T x) _ (btTubeAG K T x).toAddCommMonoid
  | Sum.inl j => Submodule.module' (leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j))
  | Sum.inr _ => Pi.module _ _ _

private noncomputable abbrev btTubeMA (K : Type u) [Field K] (T : BrauerTree) :
    ∀ x, @Module (BrauerTreeAlgebra K T) (btTubeObj K T x) _ (btTubeAG K T x).toAddCommMonoid
  | Sum.inl j => Submodule.module (leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j))
  | Sum.inr u => btStrModInst K T (btW T u.1 u.2) ((btW_spec T).2.1 u.1 u.2)

private lemma btTubeTw (K : Type u) [Field K] (T : BrauerTree) :
    ∀ x, @IsScalarTower K (BrauerTreeAlgebra K T) (btTubeObj K T x) _
      (btTubeMA K T x).toSMul (btTubeMK K T x).toSMul
  | Sum.inl j => Submodule.isScalarTower (leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j))
  | Sum.inr u => btStrMod_tower K T (btW T u.1 u.2) ((btW_spec T).2.1 u.1 u.2)

private lemma btTubeFD (K : Type u) [Field K] (T : BrauerTree) :
    ∀ x, @FiniteDimensional K (btTubeObj K T x) _ (btTubeAG K T x) (btTubeMK K T x)
  | Sum.inl j => by
    let _ : FiniteDimensional K (BrauerTreeAlgebra K T) := (btFinrank K T).1
    exact Submodule.finiteDimensional_of_le (le_top :
      (leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j)).restrictScalars K ≤ ⊤)
  | Sum.inr _ => Module.Finite.pi

private noncomputable def btTubeFR (K : Type u) [Field K] (T : BrauerTree)
    (i : Fin T.numEdges) (l l' : Fin (T.mult * T.numEdges)) (hl : l'.1 = l.1 + 1) :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    btTubeObj K T (Sum.inr (i, l)) →ₗ[BrauerTreeAlgebra K T]
      btTubeObj K T (Sum.inr (i, l')) :=
  let hw := btW_spec T
  let _ := btTubeAG K T; let _ := btTubeMA K T
  btFR K T (hw.2.1 i l) (hw.2.1 i l')
    ((congrArg (fun z => some (btW T i z)) (Fin.ext hl : l' = ⟨l.1 + 1, hl ▸ l'.2⟩)).symm ▸
      hw.2.2.1 i l (hl ▸ l'.2))

private noncomputable def btTubeFL (K : Type u) [Field K] (T : BrauerTree)
    (i : Fin T.numEdges) (l : Fin (T.mult * T.numEdges)) (hl : 0 < l.1) :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    btTubeObj K T (Sum.inr (i, l)) →ₗ[BrauerTreeAlgebra K T]
      btTubeObj K T (Sum.inr (⟨(i.1 + 1) % T.numEdges, Nat.mod_lt _ (btValency_spec T).1⟩,
        ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)) :=
  let hw := btW_spec T
  let _ := btTubeAG K T; let _ := btTubeMA K T
  btFL K T (hw.2.1 i l) (hw.2.1 _ _) (hw.2.2.2.2.2.1 i l hl)

private noncomputable def btTubeFP (K : Type u) [Field K] (T : BrauerTree)
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hpMid_iff : ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j))
    (hRad_v : ∀ j : Fin T.numEdges, btValid T (btRadP T (btD0s T j)))
    (fPj : ∀ j : Fin T.numEdges, let _ := btStrModInst K T _ (hRad_v j)
      btStrSpace K (btRadP T (btD0s T j)) →ₗ[BrauerTreeAlgebra K T] btProj K T j)
    (u : Fin T.numEdges × Fin (T.mult * T.numEdges)) (j : Fin T.numEdges)
    (hp : pMid u = some j) :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    btTubeObj K T (Sum.inr u) →ₗ[BrauerTreeAlgebra K T] btTubeObj K T (Sum.inl j) :=
  let hw := btW_spec T
  let _ := btTubeAG K T; let _ := btTubeMA K T
  let _ := btStrModInst K T _ (hw.2.1 u.1 u.2)
  let _ := btStrModInst K T _ (hRad_v j)
  (fPj j).comp (btCastStr K T (hw.2.1 u.1 u.2) (hRad_v j) ((hpMid_iff u j).mp hp)).toLinearMap

private noncomputable def btTubeGP (K : Type u) [Field K] (T : BrauerTree)
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hpMid_iff : ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j))
    (hTop_v : ∀ j : Fin T.numEdges, btValid T (btTopP T (btD0s T j)))
    (gPj : ∀ j : Fin T.numEdges, let _ := btStrModInst K T _ (hTop_v j)
      btProj K T j →ₗ[BrauerTreeAlgebra K T] btStrSpace K (btTopP T (btD0s T j)))
    (u : Fin T.numEdges × Fin (T.mult * T.numEdges)) (j : Fin T.numEdges)
    (hp : pMid u = some j) :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    btTubeObj K T (Sum.inl j) →ₗ[BrauerTreeAlgebra K T]
      btTubeObj K T (Sum.inr (⟨(u.1.1 + 1) % T.numEdges, Nat.mod_lt _ (btValency_spec T).1⟩,
        u.2)) :=
  let hw := btW_spec T
  let _ := btTubeAG K T; let _ := btTubeMA K T
  let _ := btStrModInst K T _ (hTop_v j)
  let _ := btStrModInst K T _ (hw.2.1
    ⟨(u.1.1 + 1) % T.numEdges, Nat.mod_lt _ (btValency_spec T).1⟩ u.2)
  (btCastStr K T (hTop_v j) (hw.2.1 _ u.2)
    (hw.2.2.2.2.2.2.2.2 j u ((hpMid_iff u j).mp hp)).symm).toLinearMap.comp (gPj j)

private lemma btMesh_all (K : Type u) [Field K] (T : BrauerTree)
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hpMid_iff : ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j))
    (hRad_v : ∀ j : Fin T.numEdges, btValid T (btRadP T (btD0s T j)))
    (hTop_v : ∀ j : Fin T.numEdges, btValid T (btTopP T (btD0s T j)))
    (fPj : ∀ j : Fin T.numEdges,
      let _ := btStrModInst K T _ (hRad_v j)
      btStrSpace K (btRadP T (btD0s T j)) →ₗ[BrauerTreeAlgebra K T] btProj K T j)
    (gPj : ∀ j : Fin T.numEdges,
      let _ := btStrModInst K T _ (hTop_v j)
      btProj K T j →ₗ[BrauerTreeAlgebra K T] btStrSpace K (btTopP T (btD0s T j)))
    (hfPj_inj : ∀ j, Function.Injective (fPj j))
    (hgfPj : ∀ j (v : btStrSpace K (btRadP T (btD0s T j)))
      (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      let d := btD0s T j; let v₀ := T.valency d.fst; let v₁ := T.valency d.snd
      gPj j (fPj j v) q =
        if v₁ ≤ q.1 then v ⟨q.1 - v₁, by
          have hq2 := q.2; simp only [btRadP, btTopP, List.length_append,
            List.length_replicate] at hq2 ⊢
          have := ((btValency_spec T).2.1 d.fst).2.2
          have := ((btValency_spec T).2.1 d.snd).2.2; dsimp [v₀, v₁] at *; omega⟩
        else if h1 : q.1 + 1 < v₁ then v ⟨v₀ + q.1, by
          have hv0p := ((btValency_spec T).2.1 d.fst).2.2
          have hv1p := ((btValency_spec T).2.1 d.snd).2.2
          change v₀ + q.1 < (List.replicate (v₀ - 1) false ++
            List.replicate (v₁ - 1) true).length + 1
          rw [List.length_append, List.length_replicate, List.length_replicate]; omega⟩
        else 0)
    (hgPj_surj : ∀ j (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      ∃ y : btProj K T j, gPj j y = Pi.single q 1) :
    let Alg := BrauerTreeAlgebra K T
    let e := T.numEdges; let h := T.mult * T.numEdges
    let he : 0 < e := (btValency_spec T).1
    let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
    let hw := btW_spec T
    let obj : Fin e ⊕ (Fin e × Fin h) → Type u := btTubeObj K T
    let _ := btTubeAG K T; let _ := btTubeMA K T
    let _ : ∀ i l, Module Alg (btStrSpace K (btW T i l)) :=
      fun i l => btStrModInst K T _ (hw.2.1 i l)
    let fR := btTubeFR K T
    let fL := btTubeFL K T
    let fP := btTubeFP K T pMid hpMid_iff hRad_v fPj
    let gP := btTubeGP K T pMid hpMid_iff hTop_v gPj
    let meshNeg (u : Fin e × Fin h) : Bool := !(pMid u).isSome
    ∀ (i : Fin e) (l : Fin h),
      (∀ x : obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, fL i l hL x = 0) →
        (∀ j hp, fP (i, l) j hp x = 0) → x = 0) ∧
      (∀ z : obj (Sum.inr (sh i, l)),
        ∃ (yR : ∀ hR : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))
          (yL : ∀ _ : 0 < l.1,
            obj (Sum.inr (sh i, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
          (yP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j)),
          (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR) else 0) +
          (if hL : 0 < l.1 then
            let w := fR (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
              (Nat.sub_add_cancel hL).symm (yL hL)
            if meshNeg (i, l) then -w else w else 0) -
          (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (yP j hp)) = z) ∧
      (∀ x : obj (Sum.inr (i, l)),
        (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)
          (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
        (if hL : 0 < l.1 then
          let w := fR (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
            (Nat.sub_add_cancel hL).symm (fL i l hL x)
          if meshNeg (i, l) then -w else w else 0) -
        (match hp : pMid (i, l) with
          | none => 0 | some j => gP (i, l) j hp (fP (i, l) j hp x)) = 0) ∧
      ((if hR : l.1 + 1 < h then (btW T i ⟨l.1 + 1, hR⟩).2.length + 1 else 0) +
        (if hL : 0 < l.1 then
          (btW T (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩).2.length + 1 else 0) +
        (match pMid (i, l) with | none => 0 | some j => Module.finrank K (btProj K T j)) =
        ((btW T i l).2.length + 1) + ((btW T (sh i) l).2.length + 1)) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  have hP_dim := (btProj_spec K T).1
  have hprev_per : ∀ d : T.tree.Dart, (btPrev T)^[T.valency d.fst] d = d := fun d =>
    (Function.Bijective.iterate (btNextEquiv T).bijective (T.valency d.fst)).1 (by
      change (T.nextDart)^[T.valency d.fst] _ = (T.nextDart)^[T.valency d.fst] d
      rw [(hval.2.2.2 d).1]
      have : ∀ c x, (T.nextDart)^[c] ((btPrev T)^[c] x) = x := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
            ih (btPrev T x), btNext_prev]
      exact this _ d)
  intro Alg e h he sh hw obj _ _ _ fR fL fP gP meshNeg
  let castStr := @btCastStr K _ T
  have hw_val := hw.2.1; have hw_ru := hw.2.2.1; have hw_top := hw.2.2.2.1
  have hw_m0 := hw.2.2.2.2.1; have hw_ld := hw.2.2.2.2.2.1; have hw_radTop := hw.2.2.2.2.2.2.2.2
  have hcast_ap : ∀ {s₁ s₂ : BTStr T} (h₁ : btValid T s₁) (h₂ : btValid T s₂) (heq : s₁ = s₂)
      (v : btStrSpace K s₁) (q : Fin (s₂.2.length + 1)),
      castStr h₁ h₂ heq v q = v ⟨q.1, by rw [heq]; exact q.2⟩ := by rintro s _ _ _ rfl _ _; rfl
  have hlead_ge : ∀ (b : Bool) (bs : List Bool) (c : ℕ) (hc : c ≤ bs.length),
      (∀ t (ht : t < c), bs[t]'(Nat.lt_of_lt_of_le ht hc) = b) →
      c ≤ btLeadRun b bs := fun b bs c hc hall =>
    Classical.byContradiction fun hlt => by
      have h1 := (btLeadRun_spec b bs).2.2.1 (by omega)
      have h2 := hall (btLeadRun b bs) (by omega)
      cases b <;> simp [h2] at h1
  intro i l
  let su := btW T i l; let sv := btW T (sh i) l
  let nu := su.2.length; let nv := sv.2.length
  have hsu_v := hw_val i l
  by_cases hps : ∃ j, pMid (i, l) = some j
  · rcases hps with ⟨j, hp⟩
    have hsu_eq : su = btRadP T (btD0s T j) := (hpMid_iff (i, l) j).mp hp
    have hsv_eq : sv = btTopP T (btD0s T j) := hw_radTop j (i, l) hsu_eq
    set d := btD0s T j; set v₀ := T.valency d.fst; set v₁ := T.valency d.snd
    have hv₀ : 1 ≤ v₀ := (hval.2.1 d.fst).2.2; have hv₁ : 1 ≤ v₁ := (hval.2.1 d.snd).2.2
    have hnu : nu = v₀ + v₁ - 2 := by change su.2.length = _; rw [hsu_eq]; simp [btRadP]; omega
    have hnv : nv = v₀ + v₁ - 2 := by change sv.2.length = _; rw [hsv_eq]; simp [btTopP]; omega
    have hmn : meshNeg (i, l) = false := by simp [meshNeg, hp]
    have hkt : btTailRun true su.2 = v₁ - 1 := by
      change btLeadRun true su.2.reverse = v₁ - 1
      rw [hsu_eq]; dsimp only [btRadP]; rw [List.reverse_append, List.reverse_replicate,
        List.reverse_replicate]
      rcases btLeadRun_spec true (List.replicate (v₁ - 1) true ++
        List.replicate (v₀ - 1) false) with ⟨_, hall, hnx, _⟩
      have hge1 : v₁ - 1 ≤ btLeadRun true (List.replicate (v₁ - 1) true ++
          List.replicate (v₀ - 1) false) := Classical.byContradiction fun hlt => by
        have h0 := hnx (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at h0
        simp at h0
      refine le_antisymm (Classical.byContradiction fun hgt => ?_) hge1
      have hf := hall (v₁ - 1) (Nat.lt_of_not_ge hgt)
      rw [List.getElem_append_right (by simp)] at hf; simp at hf
    have hkf : btLeadRun false su.2 = v₀ - 1 := by
      rw [hsu_eq]; dsimp only [btRadP]
      rcases btLeadRun_spec false (List.replicate (v₀ - 1) false ++
        List.replicate (v₁ - 1) true) with ⟨_, hall, hnx, _⟩
      have hge0 : v₀ - 1 ≤ btLeadRun false (List.replicate (v₀ - 1) false ++
          List.replicate (v₁ - 1) true) := Classical.byContradiction fun hlt => by
        have h0 := hnx (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at h0
        simp at h0
      refine le_antisymm (Classical.byContradiction fun hgt => ?_) hge0
      have ht := hall (v₀ - 1) (Nat.lt_of_not_ge hgt)
      rw [List.getElem_append_right (by simp)] at ht; simp at ht
    have hdn_snd : (btDarts T su.1 su.2 nu).snd = d.snd := by
      change (btDarts T su.1 su.2 su.2.length).snd = d.snd
      conv_lhs => rw [hsu_eq]
      dsimp only [btRadP]
      rw [List.length_append,
        hd_ap2 (btPrev T d) (List.replicate (v₀ - 1) false)
          (List.replicate (v₁ - 1) true) (List.replicate (v₁ - 1) true).length,
        List.length_replicate, List.length_replicate, hd_rep]
      have hdm : (fun y => btStep T y false)^[v₀ - 1] (btPrev T d) = d := by
        change (btPrev T)^[v₀ - 1] (btPrev T d) = d
        rw [← Function.iterate_succ_apply (btPrev T), Nat.succ_eq_add_one,
      show v₀ - 1 + 1 = T.valency d.fst by omega]
        exact hprev_per d
      rw [hd_rep, hdm]
      have : ∀ c (x : T.tree.Dart), ((fun y => btStep T y true)^[c] x).snd = x.snd := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih => intro x; rw [Function.iterate_succ_apply']; exact ih x
      exact this _ d
    have hru0 : btRightUp T su = if 1 < v₀ then some (su.1, su.2.take (v₀ - 2)) else none := by
      dsimp only [btRightUp]
      change (if btTailRun true su.2 + 1 < T.valency (btDarts T su.1 su.2 nu).snd
        then _ else _) = _
      rw [hkt, hdn_snd, if_neg (by omega)]
      by_cases hv : 1 < v₀
      · rw [if_neg (by change v₁ - 1 ≠ nu; omega), if_pos hv]
        congr 3; change nu - 1 - (v₁ - 1) = v₀ - 2; omega
      · rw [if_pos (by change v₁ - 1 = nu; omega), if_neg hv]
    have hR_iff : l.1 + 1 < h ↔ 1 < v₀ := by
      constructor
      · intro hR; by_contra hn
        have h0 := hw_ru i l hR; change btRightUp T su = _ at h0
        rw [hru0, if_neg hn] at h0; exact nomatch h0
      · intro hv; by_contra hn
        have h0 := (hw_top i l (by have hl2 : l.1 < h := l.2; omega)).1
        change btRightUp T su = none at h0
        rw [hru0, if_pos hv] at h0; exact nomatch h0
    have hR_info : (l.1 + 1 < h ↔ 1 < v₀) ∧
        ∀ hR : l.1 + 1 < h, (btW T i ⟨l.1 + 1, hR⟩).2.length = v₀ - 2 :=
      ⟨hR_iff, fun hR => by
        have hv : 1 < v₀ := hR_iff.mp hR
        have h0 := hw_ru i l hR; change btRightUp T su = _ at h0; rw [hru0, if_pos hv] at h0
        rw [← Option.some.inj h0, List.length_take_of_le (by change v₀ - 2 ≤ nu; omega)]⟩
    have hld0 : btLeftDown T su =
        if 1 < v₁ then some (btDarts T su.1 su.2 v₀, su.2.drop v₀) else none := by
      dsimp only [btLeftDown]; rw [hkf, show su.1.fst = d.fst by rw [hsu_eq]; rfl,
        if_pos (by omega)]
      by_cases hv : 1 < v₁
      · rw [if_neg (by change v₀ - 1 ≠ nu; omega), if_pos hv]
        simp [show v₀ - 1 + 1 = v₀ by omega]
      · rw [if_pos (by change v₀ - 1 = nu; omega), if_neg hv]
    have hL_iff : 0 < l.1 ↔ 1 < v₁ := by
      constructor
      · intro hL; by_contra hn
        have h0 := hw_ld i l hL; change btLeftDown T su = _ at h0
        rw [hld0, if_neg hn] at h0; exact nomatch h0
      · intro hv; by_contra hn
        have h0 := (hw_m0 i l (by omega)).2; change btLeftDown T su = none at h0
        rw [hld0, if_pos hv] at h0; exact nomatch h0
    have hL_info : (0 < l.1 ↔ 1 < v₁) ∧
        ∀ hL : 0 < l.1,
          (btW T (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩).2.length = v₁ - 2 :=
      ⟨hL_iff, fun hL => by
        have hv : 1 < v₁ := hL_iff.mp hL
        have h0 := hw_ld i l hL; change btLeftDown T su = _ at h0; rw [hld0, if_pos hv] at h0
        rw [← Option.some.inj h0, List.length_drop]; change nu - v₀ = _; omega⟩
    have hpm_some : ∀ (fn : ∀ j', pMid (i, l) = some j' → obj (Sum.inr (sh i, l))),
        (match hp' : pMid (i, l) with | none => 0 | some j' => fn j' hp') = fn j hp :=
      fun fn => by
        split
        · next h0 => exact nomatch hp.symm.trans h0
        · next j' h0 => cases Option.some.inj (hp.symm.trans h0); rfl
    refine ⟨fun x _ _ hP => by
        let _ := btStrModInst K T _ (hRad_v j)
        have h0f : fPj j (castStr (hw_val i l) (hRad_v j) hsu_eq x) = fPj j 0 := by
          have h1 := hP j hp; dsimp only [fP, btTubeFP, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap] at h1
          exact h1.trans (map_zero (fPj j)).symm
        exact (castStr (hw_val i l) (hRad_v j) hsu_eq).injective
          ((hfPj_inj j h0f).trans (map_zero _).symm),
      fun z => by
        let _ := btStrModInst K T _ (hTop_v j); let _ := btStrMod_tower K T _ (hTop_v j)
        let y₀ : obj (Sum.inl j) :=
          ∑ q, ((castStr (hTop_v j) (hw_val (sh i) l) hsv_eq.symm).symm (-z) q) •
            (hgPj_surj j q).choose
        refine ⟨fun _ => 0, fun _ => 0, fun j' hp' =>
          (show j = j' from Option.some.inj (hp.symm.trans hp')) ▸ y₀, ?_⟩
        have hg_hit : gP (i, l) j hp y₀ = -z := by
          dsimp only [gP, btTubeGP, y₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [map_sum, show (∑ q, (gPj j)
              (((castStr (hTop_v j) (hw_val (sh i) l) hsv_eq.symm).symm (-z) q) •
                (hgPj_surj j q).choose)) =
              (castStr (hTop_v j) (hw_val (sh i) l) hsv_eq.symm).symm (-z) by
            trans ∑ q, ((castStr (hTop_v j) (hw_val (sh i) l) hsv_eq.symm).symm (-z) q) •
              (Pi.single q (1 : K) : btStrSpace K (btTopP T (btD0s T j)))
            · refine Finset.sum_congr rfl fun q _ => ?_
              rw [← IsScalarTower.algebraMap_smul Alg, (gPj j).map_smul,
                IsScalarTower.algebraMap_smul, (hgPj_surj j q).choose_spec]
            · ext q; simp [Pi.single_apply]]
          exact (castStr (hTop_v j) (hw_val (sh i) l) hsv_eq.symm).apply_symm_apply (-z)
        rw [hpm_some]; dsimp only
        have h0R : ((if hR : l.1 + 1 < h then
            fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) 0 else 0) : obj (Sum.inr (sh i, l))) = 0 := by
          by_cases hR : l.1 + 1 < h
          · rw [dif_pos hR, map_zero]
          · rw [dif_neg hR]
        have h0L : (if hL : 0 < l.1 then
            let w := fR (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
              (Nat.sub_add_cancel hL).symm 0
            if meshNeg (i, l) then -w else w else 0) = 0 := by
          by_cases hL : 0 < l.1 <;> simp [hL]
        rw [h0R, h0L, add_zero, zero_sub, hg_hit, neg_neg],
      fun x => funext fun q => by
        simp only [Pi.sub_apply, Pi.add_apply]
        have hpm_q : (match hp' : pMid (i, l) with
            | none => (0 : obj (Sum.inr (sh i, l)))
            | some j' => gP (i, l) j' hp' (fP (i, l) j' hp' x)) =
            gP (i, l) j hp (fP (i, l) j hp x) := hpm_some _
        rw [hpm_q]
        simp only [hmn, Bool.false_eq_true, ↓reduceIte]
        have hq2 : q.1 ≤ v₀ + v₁ - 2 := by have := q.2; change q.1 < nv + 1 at this; omega
        have hgp : gP (i, l) j hp (fP (i, l) j hp x) q =
            if h0 : v₁ ≤ q.1 then x ⟨q.1 - v₁, by change _ < nu + 1; omega⟩
            else if h1 : q.1 + 1 < v₁ then x ⟨v₀ + q.1, by change _ < nu + 1; omega⟩
            else 0 := by
          dsimp only [gP, btTubeGP, fP, btTubeFP, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [hcast_ap, hgfPj j]; dsimp only
          split_ifs <;> [exact hcast_ap _ _ _ x _; exact hcast_ap _ _ _ x _; rfl]
        have hrf : ((if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)
            (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) : obj (Sum.inr (sh i, l))) q =
            if h0 : v₁ ≤ q.1 then x ⟨q.1 - v₁, by change _ < nu + 1; omega⟩ else 0 := by
          by_cases hR : l.1 + 1 < h
          · have hv := hR_info.1.mp hR; have hlR := hR_info.2 hR
            rw [dif_pos hR]; dsimp only [fL, btTubeFL, fR, btTubeFR]
            rw [btFL_apply,
              dif_neg (by change ¬ nv < (btW T i ⟨l.1 + 1, hR⟩).2.length; omega)]
            by_cases h0 : v₁ ≤ q.1
            · rw [dif_pos (by change nv - _ ≤ q.1; omega), dif_pos h0, btFR_apply,
                dif_pos (by dsimp; change _ ≤ nu; omega)]
              congr 1; exact Fin.ext (by dsimp; change q.1 - (nv - _) = _; omega)
            · rw [dif_neg (by change ¬ nv - _ ≤ q.1; omega), dif_neg h0]
          · have := mt hR_info.1.mpr hR
            rw [dif_neg hR, Pi.zero_apply, dif_neg (by omega)]
        have hlf : ((if hL : 0 < l.1 then
            fR (sh i) ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
              (Nat.sub_add_cancel hL).symm (fL i l hL x) else 0) :
            obj (Sum.inr (sh i, l))) q =
            if h1 : q.1 + 1 < v₁ then x ⟨v₀ + q.1, by change _ < nu + 1; omega⟩ else 0 := by
          by_cases hL : 0 < l.1
          · have hv := hL_info.1.mp hL; have hlL := hL_info.2 hL
            rw [dif_pos hL]; dsimp only [fR, btTubeFR, fL, btTubeFL]; rw [btFR_apply]
            by_cases h1 : q.1 + 1 < v₁
            · rw [dif_pos (by omega), dif_pos h1, btFL_apply,
                dif_pos (by change (btW T (sh i) ⟨l.1 - 1, _⟩).2.length < nu; omega)]
              congr 1; exact Fin.ext (by
                have hnu_v : nu = (v₀ - 1) + (v₁ - 1) := by
                  change su.2.length = _; rw [hsu_eq]; dsimp only [btRadP]
                  rw [List.length_append, List.length_replicate, List.length_replicate]
                change nu - (btW T (sh i) ⟨l.1 - 1, _⟩).2.length + q.1 = v₀ + q.1
                rw [hlL]; omega)
            · rw [dif_neg (by omega), dif_neg h1]
          · have := mt hL_info.1.mpr hL
            rw [dif_neg hL, Pi.zero_apply, dif_neg (by omega)]
        refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) hrf hlf) hgp).trans ?_
        rw [Pi.zero_apply]
        by_cases h0 : v₁ ≤ q.1
        · rw [dif_pos h0, dif_neg (by omega), dif_pos h0]; abel
        · rw [dif_neg h0, dif_neg h0]
          by_cases h1 : q.1 + 1 < v₁ <;> simp only [h1, ↓reduceDIte] <;> abel,
      by rw [hp]; dsimp only; rw [hP_dim j]
         have h1 : (if hR : l.1 + 1 < h then (btW T i ⟨l.1 + 1, hR⟩).2.length + 1 else 0) =
             v₀ - 1 := by
           by_cases hR : l.1 + 1 < h
           · rw [dif_pos hR, hR_info.2 hR]; have := hR_info.1.mp hR; omega
           · rw [dif_neg hR]; have := mt hR_info.1.mpr hR; omega
         have h2 : (if hL : 0 < l.1 then (btW T (sh i) ⟨l.1 - 1, by omega⟩).2.length + 1
             else 0) = v₁ - 1 := by
           by_cases hL : 0 < l.1
           · rw [dif_pos hL, hL_info.2 hL]; have := hL_info.1.mp hL; omega
           · rw [dif_neg hL]; have := mt hL_info.1.mpr hL; omega
         change _ + _ + (v₀ + v₁) = (nu + 1) + (nv + 1); rw [h1, h2, hnu, hnv]; omega⟩
  · have hp : pMid (i, l) = none := by
      cases h0 : pMid (i, l)
      · rfl
      · next j => exact absurd ⟨j, h0⟩ hps
    have hmn : meshNeg (i, l) = true := by simp [meshNeg, hp]
    have hnot_rad : ∀ d : T.tree.Dart, btColor T d.fst = false → su ≠ btRadP T d :=
      fun d hc he => by
        have hj : btD0s T (btDIdx T d) = d := (btDIdx_spec T d).2.2.2 hc
        have he' : btW T i l = btRadP T (btD0s T (btDIdx T d)) := by rw [hj]; exact he
        have h0 := (hpMid_iff (i, l) (btDIdx T d)).mpr he'
        exact nomatch (hp.symm.trans h0)
    let kf := btLeadRun false su.2; let kt := btTailRun true su.2
    rcases btLeadRun_spec false su.2 with ⟨hkf_le, hkf_all, hkf_nx, _⟩
    have hl_lt : l.1 < h := l.2
    rcases btLeadRun_spec true su.2.reverse with ⟨hkt_le0, hkt_all, hkt_nx0, _⟩
    have hkt_def : btLeadRun true su.2.reverse = kt := rfl
    have hkt_le : kt ≤ nu := by
      have h0 : btLeadRun true su.2.reverse ≤ su.2.length := by simpa using hkt_le0
      exact h0
    have hkt_nx : ∀ h : kt < nu,
        su.2.reverse[kt]'(by rw [List.length_reverse]; exact h) = !true := fun h =>
      hkt_nx0 (by rw [List.length_reverse]; exact h)
    have hgap : kf + 1 = T.valency su.1.fst →
        kt + 1 = T.valency (btDarts T su.1 su.2 nu).snd → kf + kt < nu := fun h1 h2 => by
      have hle : kf + kt ≤ nu := Classical.byContradiction fun hg => by
        have hf := hkf_all (nu - kt) (by omega)
        have ht := hkt_all (kt - 1) (by omega); rw [List.getElem_reverse] at ht
        simp only [show su.2.length - 1 - (kt - 1) = nu - kt by change nu - 1 - _ = _; omega]
          at ht
        exact Bool.false_ne_true (hf.symm.trans ht)
      refine lt_of_le_of_ne hle fun heq => ?_
      let d := T.nextDart su.1
      have hsu_bs : su.2 = List.replicate kf false ++ List.replicate kt true :=
        List.ext_getElem
            (by simp only [List.length_append, List.length_replicate]; change nu = _; omega)
            fun q _ _ => by
          by_cases hq : q < kf
          · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hq),
              List.getElem_replicate]
            exact hkf_all q hq
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            have := hkt_all (nu - 1 - q) (by change _ < kt; omega)
            rw [List.getElem_reverse] at this
            convert this using 2; change q = nu - 1 - (nu - 1 - q); omega
      have hd_mid : btDarts T su.1 su.2 kf = d := by
        conv_lhs => rw [hsu_bs]
        rw [hd_ap1 su.1 (List.replicate kf false) _ kf (by simp), hd_rep]
        conv_rhs => rw [← hprev_per d, show T.valency d.fst = kf + 1 from h1.symm,
          Function.iterate_succ_apply]
        simp [d, btPrev_next]; rfl
      have hdn_s : (btDarts T su.1 su.2 nu).snd = d.snd := by
        have : ∀ c ≤ kt, (btDarts T su.1 su.2 (kf + c)).snd = d.snd := by
          intro c; induction c with
          | zero => intro _; simp [hd_mid]
          | succ c ih =>
            intro hc; rw [show kf + (c + 1) = (kf + c) + 1 by omega,
              hd_step _ _ _ (by change _ < nu; omega),
              show su.2[kf + c]'(by change _ < nu; omega) = true by
                exact (getElem_congr_coll hsu_bs).trans (by
              rw [List.getElem_append_right (by simp)]; simp)]
            exact ih (by omega)
        simpa [heq] using this kt le_rfl
      refine hnot_rad d hsu_v.1 (Prod.ext (by simp [btRadP, d, btPrev_next]) ?_)
      dsimp only [btRadP]; rw [hsu_bs,
        show T.valency d.fst - 1 = kf by change T.valency su.1.fst - 1 = _; omega,
        show T.valency d.snd - 1 = kt by rw [← hdn_s]; omega]
    have hkt_max : ¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd →
        kt + 1 = T.valency (btDarts T su.1 su.2 nu).snd := fun hn => by
      rcases Nat.eq_zero_or_pos kt with _ | hpos
      · have := (hval.2.1 (btDarts T su.1 su.2 nu).snd).2.2; omega
      · have hall_t : ∀ t (ht : t < kt), su.2[nu - kt + t]'(by change _ < nu; omega) = true :=
          fun t ht => by
            have := hkt_all (kt - 1 - t) (by omega); rw [List.getElem_reverse] at this
            convert this using 2; change _ = nu - 1 - _; omega
        have hsnd : ∀ c ≤ kt, (btDarts T su.1 su.2 (nu - c)).snd =
            (btDarts T su.1 su.2 nu).snd := by
          intro c; induction c with
          | zero => intro _; rfl
          | succ c ih =>
            intro hc; have hs0 := hd_step su.1 su.2 (nu - (c + 1)) (by change _ < nu; omega)
            rw [show nu - (c + 1) + 1 = nu - c by omega,
              show su.2[nu - (c + 1)]'(by change _ < nu; omega) = true by
                convert hall_t (kt - (c + 1)) (by omega) using 2; omega] at hs0
            exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
        have hb := hsu_v.2 (nu - kt) kt true hpos (by change _ ≤ nu; omega) hall_t
        have hsn : (btDarts T su.1 su.2 (nu - kt)).snd =
          (btDarts T su.1 su.2 nu).snd := hsnd kt le_rfl
        dsimp only [btRunVert] at hb; rw [if_pos rfl, hsn] at hb; omega
    set w₀ := T.valency (btStep T (btDarts T su.1 su.2 nu) true).fst
    set v₁ := T.valency (btStepInv T su.1 false).snd
    have hw₀ : 1 ≤ w₀ := (hval.2.1 _).2.2; have hv₁ : 1 ≤ v₁ := (hval.2.1 _).2.2
    have hR_spec : (l.1 + 1 < h ↔
          (kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd ∨ kt < nu)) ∧
        ∀ hR : l.1 + 1 < h,
          (kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd →
            btW T i ⟨l.1 + 1, hR⟩ = (su.1, su.2 ++ true :: List.replicate (w₀ - 1) false)) ∧
          (¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd →
            btW T i ⟨l.1 + 1, hR⟩ = (su.1, su.2.take (nu - 1 - kt))) := by
      have h1 : ∀ hR : l.1 + 1 < h, _ := fun hR => hw_ru i l hR
      refine ⟨⟨fun hR => by
          have hru := h1 hR; change btRightUp T su = _ at hru; dsimp [btRightUp] at hru
          by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · exact Or.inl ha
          · rw [if_neg ha] at hru
            have hne : kt ≠ nu := fun he => by
              rw [if_pos he] at hru; exact nomatch hru
            exact Or.inr (by omega),
        fun hor => Classical.byContradiction fun hn => by
          have hru := (hw_top i l (by change l.1 < h at hl_lt; omega)).1
          change btRightUp T su = none at hru; dsimp only [btRightUp] at hru
          by_cases g1 : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · change (if _ then _ else _) = none at hru; rw [if_pos g1] at hru
            exact nomatch hru
          · change (if _ then _ else _) = none at hru; rw [if_neg g1] at hru
            have hlt : kt < nu := hor.resolve_left g1
            rw [if_neg (show kt ≠ nu by omega)] at hru; exact nomatch hru⟩,
        fun hR => ⟨fun ha => by
            have hru := h1 hR; change btRightUp T su = _ at hru; dsimp [btRightUp] at hru
            rw [if_pos ha] at hru; exact (Option.some.inj hru).symm,
          fun hna => by
            have hru := h1 hR; change btRightUp T su = _ at hru; dsimp [btRightUp] at hru
            rw [if_neg hna] at hru; split_ifs at hru
            exact (Option.some.inj hru).symm⟩⟩
    have hL_sub : l.1 - 1 < h := lt_of_le_of_lt (Nat.sub_le l.1 1) l.2
    have hL_spec : (0 < l.1 ↔ (kf + 1 ≠ T.valency su.1.fst ∨ kf < nu)) ∧
        ∀ hL : 0 < l.1,
          (kf + 1 = T.valency su.1.fst →
            btW T (sh i) ⟨l.1 - 1, hL_sub⟩ =
              (btDarts T su.1 su.2 (kf + 1), su.2.drop (kf + 1))) ∧
          (kf + 1 ≠ T.valency su.1.fst →
            btW T (sh i) ⟨l.1 - 1, hL_sub⟩ =
              ((fun x => btStepInv T x true)^[v₁ - 1] (btStepInv T su.1 false),
                List.replicate (v₁ - 1) true ++ false :: su.2)) :=
      ⟨⟨fun hL => by
          have hld := hw_ld i l hL; change btLeftDown T su = _ at hld
          dsimp only [btLeftDown] at hld
          by_cases hm : kf + 1 = T.valency su.1.fst
          · change (if _ then _ else _) = _ at hld; rw [if_pos hm] at hld
            have hne : kf ≠ nu := fun he => by
              rw [if_pos he] at hld; exact nomatch hld
            exact Or.inr (by change kf ≤ nu at hkf_le; omega)
          · exact Or.inl hm,
        fun hor => Classical.byContradiction fun hn => by
          have hld := (hw_m0 i l (by omega)).2
          change btLeftDown T su = none at hld; dsimp only [btLeftDown] at hld
          by_cases g1 : kf + 1 = T.valency su.1.fst
          · change (if _ then _ else _) = none at hld; rw [if_pos g1] at hld
            have h2 : kf < nu := hor.resolve_left (not_not.mpr g1)
            rw [if_neg (show kf ≠ nu by omega)] at hld; exact nomatch hld
          · change (if _ then _ else _) = none at hld; rw [if_neg g1] at hld
            exact nomatch hld⟩,
       fun hL => ⟨fun hm => by
          have hld := hw_ld i l hL; change btLeftDown T su = _ at hld; dsimp [btLeftDown] at hld
          rw [if_pos hm] at hld; split_ifs at hld; exact (Option.some.inj hld).symm,
        fun hnm => by
          have hld := hw_ld i l hL; change btLeftDown T su = _ at hld; dsimp [btLeftDown] at hld
          rw [if_neg hnm] at hld; exact (Option.some.inj hld).symm⟩⟩
    have hlenR : ∀ hR : l.1 + 1 < h, (btW T i ⟨l.1 + 1, hR⟩).2.length =
        if kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd then nu + w₀ else nu - 1 - kt :=
      fun hR => by
        by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
        · rw [if_pos ha, (hR_spec.2 hR).1 ha]
          simp only [List.length_append, List.length_cons, List.length_replicate]
          change nu + _ = _; omega
        · rw [if_neg ha, (hR_spec.2 hR).2 ha, List.length_take_of_le (by change _ ≤ nu; omega)]
    have hlenL : ∀ hL : 0 < l.1, (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length =
        if kf + 1 = T.valency su.1.fst then nu - 1 - kf else nu + v₁ := fun hL => by
      by_cases hm : kf + 1 = T.valency su.1.fst
      · rw [if_pos hm, (hL_spec.2 hL).1 hm, List.length_drop]; change nu - _ = _; omega
      · rw [if_neg hm, (hL_spec.2 hL).2 hm]
        simp only [List.length_append, List.length_replicate, List.length_cons]
        change _ + (nu + 1) = _; omega
    have hnv_R : ∀ hR : l.1 + 1 < h,
        (kf + 1 = T.valency su.1.fst → nv + (kf + 1) = (btW T i ⟨l.1 + 1, hR⟩).2.length) ∧
        (kf + 1 ≠ T.valency su.1.fst → nv = (btW T i ⟨l.1 + 1, hR⟩).2.length + v₁) :=
      fun hR => by
        have hld : btLeftDown T (btW T i ⟨l.1 + 1, hR⟩) = some sv := by
          simpa using hw_ld i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)
        have h1eq : (btW T i ⟨l.1 + 1, hR⟩).1 = su.1 := by
          by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · rw [(hR_spec.2 hR).1 ha]
          · rw [(hR_spec.2 hR).2 ha]
        have hkf_bound : btLeadRun false (btW T i ⟨l.1 + 1, hR⟩).2 ≤ kf ∧
            (kf + 1 = T.valency su.1.fst →
              btLeadRun false (btW T i ⟨l.1 + 1, hR⟩).2 = kf) := by
          by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · have heq : btLeadRun false (btW T i ⟨l.1 + 1, hR⟩).2 = kf := by
              rw [(hR_spec.2 hR).1 ha]
              let bsR := su.2 ++ true :: List.replicate (w₀ - 1) false
              rcases btLeadRun_spec false bsR with ⟨_, g2, _, _⟩
              have hge := hlead_ge false bsR kf
                (by simp only [bsR, List.length_append, List.length_cons, List.length_replicate]
                    change kf ≤ nu + _; have := hkf_le; change kf ≤ nu at this; omega)
                fun t ht => by
                  dsimp only [bsR]
                  rw [List.getElem_append_left (lt_of_lt_of_le ht hkf_le)]; exact hkf_all t ht
              by_contra hne
              have hf := g2 kf (lt_of_le_of_ne hge fun h => hne h.symm)
              dsimp only [bsR] at hf
              by_cases hlt : kf < nu
              · rw [List.getElem_append_left hlt] at hf
                exact Bool.false_ne_true (hf.symm.trans (hkf_nx hlt))
              · have hke : kf = su.2.length := by
                  have := hkf_le; change kf ≤ nu at this; change kf = nu; omega
                have hf' : (su.2 ++ true :: List.replicate (w₀ - 1) false)[su.2.length]'(by simp) =
                    false := by simpa only [hke] using hf
                rw [List.getElem_append_right le_rfl] at hf'; simp at hf'
            exact ⟨le_of_eq heq, fun _ => heq⟩
          · rw [(hR_spec.2 hR).2 ha]
            have hklt : kt < nu := (hR_spec.1.mp hR).resolve_left ha
            rcases btLeadRun_spec false (su.2.take (nu - 1 - kt)) with ⟨g1, g2, _, _⟩
            rw [List.length_take_of_le (by change _ ≤ nu; omega)] at g1
            have hle1 : btLeadRun false (su.2.take (nu - 1 - kt)) ≤ kf := by
              by_contra hg; have hf := g2 kf (by omega); rw [List.getElem_take] at hf
              exact Bool.false_ne_true (hf.symm.trans (hkf_nx (by change kf < nu; omega)))
            refine ⟨hle1, fun hm => le_antisymm hle1 ?_⟩
            have := hgap hm (hkt_max ha)
            exact hlead_ge false (su.2.take (nu - 1 - kt)) kf
              (by rw [List.length_take_of_le (by change _ ≤ nu; omega)]; omega)
              fun t ht => by rw [List.getElem_take]; exact hkf_all t ht
        have hkf_lt : kf + 1 ≤ T.valency su.1.fst := by
          rcases Nat.eq_zero_or_pos kf with h0 | hp'
          · rw [h0]; exact (hval.2.1 _).2.2
          · have hb0 := hsu_v.2 0 kf false hp' (by
                have := hkf_le; change kf ≤ nu at this; change 0 + kf ≤ nu; omega)
              fun t ht => by simpa only [zero_add] using hkf_all t ht
            have hb0' : kf < T.valency (btDarts T su.1 su.2 0).fst := by
              simpa only [btRunVert, Bool.false_eq_true, ↓reduceIte] using hb0
            have hd0s : btDarts T su.1 su.2 0 = su.1 := by simp [btDarts]
            rw [hd0s] at hb0'; omega
        dsimp only [btLeftDown] at hld; rw [h1eq] at hld
        exact ⟨fun hm => by
            have hleR := (btLeadRun_spec false (btW T i ⟨l.1 + 1, hR⟩).2).1
            rw [hkf_bound.2 hm] at hleR hld; rw [if_pos hm] at hld
            have hkfn : kf ≠ (btW T i ⟨l.1 + 1, hR⟩).2.length := fun he => by
              rw [if_pos he] at hld; exact nomatch hld
            rw [if_neg hkfn] at hld
            have := congrArg (fun z => z.2.length) (Option.some.inj hld).symm
            simp only [List.length_drop] at this; change nv = _ at this; omega,
          fun hnm => by
            rw [if_neg (by have := hkf_bound.1; omega)] at hld
            have := congrArg (fun z => z.2.length) (Option.some.inj hld).symm
            simp only [List.length_append, List.length_replicate, List.length_cons] at this
            change nv = _ at this; omega⟩
    have hnv_L : ∀ hL : 0 < l.1,
        (¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd →
          nv + (kt + 1) = (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length) := fun hL hna => by
      have hru : btRightUp T (btW T (sh i) ⟨l.1 - 1, hL_sub⟩) = some sv := by
        have h0 := hw_ru (sh i) ⟨l.1 - 1, hL_sub⟩ (by dsimp; change l.1 - 1 + 1 < h; omega)
        rwa [show (⟨l.1 - 1 + 1, _⟩ : Fin h) = l from Fin.ext (by dsimp; omega)] at h0
      have hd_end : btDarts T (btW T (sh i) ⟨l.1 - 1, by omega⟩).1
          (btW T (sh i) ⟨l.1 - 1, by omega⟩).2
          (btW T (sh i) ⟨l.1 - 1, by omega⟩).2.length = btDarts T su.1 su.2 nu := by
        by_cases hm : kf + 1 = T.valency su.1.fst
        · have hklt : kf < nu := (hL_spec.1.mp hL).resolve_left (not_not.mpr hm)
          rw [(hL_spec.2 hL).1 hm]; dsimp only [List.length_drop]
          have hap := hd_ap2 su.1 (su.2.take (kf + 1)) (su.2.drop (kf + 1)) (nu - (kf + 1))
          have htk : (su.2.take (kf + 1)).length = kf + 1 :=
            List.length_take_of_le (by change _ ≤ nu; omega)
          have hdt : btDarts T su.1 (su.2.take (kf + 1)) (kf + 1) =
              btDarts T su.1 su.2 (kf + 1) := by
            conv_rhs => rw [← List.take_append_drop (kf + 1) su.2]
            exact (hd_ap1 su.1 (su.2.take (kf + 1)) (su.2.drop (kf + 1)) (kf + 1)
              (le_of_eq htk.symm)).symm
          have hdl : (su.2.drop (kf + 1)).length = nu - (kf + 1) := List.length_drop
          rw [List.take_append_drop, htk, hdt, show kf + 1 + (nu - (kf + 1)) = nu by omega] at hap
          rw [hdl]; exact hap.symm
        · rw [(hL_spec.2 hL).2 hm]; dsimp only
          rw [show List.replicate (v₁ - 1) true ++ false :: su.2 =
              (List.replicate (v₁ - 1) true ++ [false]) ++ su.2 by simp,
            List.length_append, hd_ap2 _ (List.replicate (v₁ - 1) true ++ [false]) su.2]
          congr 1; simp only [List.length_append, List.length_replicate, List.length_singleton]
          rw [hd_step _ _ (v₁ - 1) (by simp),
            hd_ap1 _ (List.replicate (v₁ - 1) true) [false] (v₁ - 1) (by simp), hd_rep,
            show (List.replicate (v₁ - 1) true ++ [false])[v₁ - 1]'(by simp) = false by
              rw [List.getElem_append_right (by simp)]; simp]
          have hc : ∀ c x, (fun y => btStep T y true)^[c]
              ((fun y => btStepInv T y true)^[c] x) = x := by
            intro c; induction c with
            | zero => intro _; rfl
            | succ c ih =>
              intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
                ih, (btStep_spec T x true).2.1]
          rw [hc, (btStep_spec T su.1 false).2.1]
      have hktL : btTailRun true (btW T (sh i) ⟨l.1 - 1, by omega⟩).2 = kt := by
        by_cases hm : kf + 1 = T.valency su.1.fst
        · rw [(hL_spec.2 hL).1 hm]; change btLeadRun true (su.2.drop (kf + 1)).reverse = kt
          rw [List.reverse_drop]
          have hlt_g := hgap hm (hkt_max hna)
          let bsL1 := su.2.reverse.take (su.2.length - (kf + 1))
          rcases btLeadRun_spec true bsL1 with ⟨_, b2, _, _⟩
          have hge1 := hlead_ge true bsL1 kt
            (by dsimp only [bsL1]; rw [List.length_take_of_le (by simp)]
                change kt ≤ nu - _; omega)
            fun t ht => by dsimp only [bsL1]; rw [List.getElem_take]; exact hkt_all t ht
          by_contra hne
          have ht := b2 kt (lt_of_le_of_ne hge1 fun h => hne h.symm)
          dsimp only [bsL1] at ht; rw [List.getElem_take] at ht
          exact Bool.false_ne_true ((hkt_nx (by omega)).symm.trans ht)
        · rw [(hL_spec.2 hL).2 hm]; change btLeadRun true _ = kt; dsimp only
          rw [show List.replicate (v₁ - 1) true ++ false :: su.2 =
              (List.replicate (v₁ - 1) true ++ [false]) ++ su.2 by simp,
            List.reverse_append, List.reverse_append, List.reverse_singleton]
          let bsL2 := su.2.reverse ++ [false] ++ (List.replicate (v₁ - 1) true).reverse
          rcases btLeadRun_spec true bsL2 with ⟨_, b2, _, _⟩
          have hge2 := hlead_ge true bsL2 kt
            (by simp only [bsL2, List.length_append, List.length_reverse, List.length_singleton,
                  List.length_replicate]
                have h0 : kt ≤ su.2.length := hkt_le; omega)
            fun t ht => by
              have htr : t < su.2.reverse.length := by
                rw [List.length_reverse]; exact lt_of_lt_of_le ht hkt_le
              have he1 : bsL2 =
                  su.2.reverse ++ ([false] ++ (List.replicate (v₁ - 1) true).reverse) :=
                List.append_assoc _ _ _
              simp only [he1, List.getElem_append_left htr]; exact hkt_all t ht
          by_contra hne
          have hkt_b : kt < btLeadRun true bsL2 :=
            lt_of_le_of_ne hge2 fun he =>
              hne (by simpa only [bsL2, List.append_assoc] using he.symm)
          have hkt_ln : kt < (su.2.reverse ++
              ([false] ++ (List.replicate (v₁ - 1) true).reverse)).length := by
            simpa only [bsL2, List.append_assoc] using
              lt_of_lt_of_le hkt_b (btLeadRun_spec true bsL2).1
          have ht : (su.2.reverse ++
              ([false] ++ (List.replicate (v₁ - 1) true).reverse))[kt]'hkt_ln = true :=
            (getElem_congr_coll (List.append_assoc su.2.reverse [false]
              (List.replicate (v₁ - 1) true).reverse).symm).trans (b2 kt hkt_b)
          by_cases hlt : kt < nu
          · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hlt)] at ht
            exact Bool.false_ne_true ((hkt_nx hlt).symm.trans ht)
          · have hke : kt = su.2.reverse.length := by
              rw [List.length_reverse]; change kt = nu; omega
            rw [List.getElem_append_right (le_of_eq hke.symm)] at ht
            simp only [hke, tsub_self, List.cons_append, List.getElem_cons_zero,
              Bool.false_eq_true] at ht
      dsimp only [btRightUp] at hru; rw [hd_end, hktL, if_neg hna] at hru
      have hleL : kt ≤ (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length := by
        have h0 := (btLeadRun_spec true (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.reverse).1
        rw [List.length_reverse] at h0; exact hktL ▸ h0
      have hktn : kt ≠ (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length := fun he => by
        rw [if_pos he] at hru; exact nomatch hru
      rw [if_neg hktn] at hru
      have := congrArg (fun z => z.2.length) (Option.some.inj hru).symm
      rw [List.length_take_of_le (by omega)] at this; change nv = _ at this; omega
    refine ⟨fun x hRx hLx _ => funext fun p => ?_,
      fun z => ?_, fun x => funext fun q => ?_, ?_⟩
    · have hp2 : p.1 ≤ nu := by have := p.2; change p.1 < nu + 1 at this; omega
      by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
      · have hR := hR_spec.1.mpr (Or.inl ha)
        have h0 := congrFun (hRx hR) ⟨p.1, by rw [hlenR hR, if_pos ha]; omega⟩
        dsimp [fR, btTubeFR] at h0; rwa [btFR_apply, dif_pos hp2] at h0
      · by_cases hm : kf + 1 = T.valency su.1.fst
        · have := hgap hm (hkt_max ha)
          by_cases hplo : p.1 ≤ nu - 1 - kt
          · have hR := hR_spec.1.mpr (Or.inr (by omega))
            have h0 := congrFun (hRx hR) ⟨p.1, by rw [hlenR hR, if_neg ha]; omega⟩
            dsimp [fR, btTubeFR] at h0; rwa [btFR_apply, dif_pos hp2] at h0
          · have hL := hL_spec.1.mpr (Or.inr (by omega))
            have hlL := (hlenL hL).trans (if_pos hm)
            have h0 := congrFun (hLx hL) ⟨p.1 - (kf + 1), by rw [hlL]; omega⟩
            dsimp only [fL, btTubeFL] at h0
            rw [btFL_apply,
              dif_pos (by change (btW T (sh i) ⟨l.1 - 1, _⟩).2.length < nu; omega)] at h0
            exact (congrArg x (Fin.ext (by
              change p.1 = nu - (btW T (sh i) ⟨l.1 - 1, _⟩).2.length + (p.1 - (kf + 1))
              omega))).trans h0
        · have hL := hL_spec.1.mpr (Or.inl hm)
          have hlL := (hlenL hL).trans (if_neg hm)
          have h0 := congrFun (hLx hL) ⟨v₁ + p.1, by rw [hlL]; omega⟩
          dsimp only [fL, btTubeFL] at h0
          rw [btFL_apply,
            dif_neg (by change ¬ (btW T (sh i) ⟨l.1 - 1, _⟩).2.length < nu; omega),
            dif_pos (by
              change (btW T (sh i) ⟨l.1 - 1, _⟩).2.length - nu ≤ v₁ + p.1; omega)] at h0
          exact (congrArg x (Fin.ext (by
            change p.1 = v₁ + p.1 - ((btW T (sh i) ⟨l.1 - 1, _⟩).2.length - nu)
            omega))).trans h0
    · have hpm_none : ∀ (fn : ∀ j', pMid (i, l) = some j' →
            btTubeObj K T (Sum.inr (⟨(i.1 + 1) % T.numEdges,
              Nat.mod_lt _ (btValency_spec T).1⟩, l))),
          (match hp' : pMid (i, l) with | none => 0 | some j' => fn j' hp') = 0 :=
        fun fn => by
          split
          · rfl
          · next j' h0 => exact nomatch hp.symm.trans h0
      simp only [hmn, ↓reduceIte]
      by_cases hm : kf + 1 = T.valency su.1.fst
      · have hR : l.1 + 1 < h := by
          by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · exact hR_spec.1.mpr (Or.inl ha)
          · have := hgap hm (hkt_max ha); exact hR_spec.1.mpr (Or.inr (by omega))
        have hnvR := (hnv_R hR).1 hm
        refine ⟨fun hR' q => if hq : kf + 1 ≤ q.1 then
            z ⟨q.1 - (kf + 1), by
              have hqlt : q.1 < (btW T i ⟨l.1 + 1, hR'⟩).2.length + 1 := q.2
              have hnvR' := (hnv_R hR').1 hm; change _ < nv + 1; omega⟩ else 0,
          fun _ => 0,
            (fun j' (h' : pMid (i, l) = some j') =>
              (nomatch hp.symm.trans h' : obj (Sum.inl j'))),
            ?_⟩
        rw [hpm_none, sub_zero]; refine funext fun q => ?_
        have hq2 : q.1 ≤ nv := by have := q.2; change q.1 < nv + 1 at this; omega
        have h0L : (if hL : 0 < l.1 then
            -(fR (sh i) ⟨l.1 - 1, hL_sub⟩ l (Nat.sub_add_cancel hL).symm 0) else 0) = 0 := by
          by_cases hL : 0 < l.1 <;> simp [hL]
        rw [h0L, add_zero, dif_pos hR]
        dsimp only [fL, btTubeFL]
        rw [btFL_apply, dif_pos (by change nv < (btW T i ⟨l.1 + 1, hR⟩).2.length; omega),
          dif_pos (by dsimp; change kf + 1 ≤ _ - nv + q.1; omega)]
        congr 1; exact Fin.ext (by dsimp; change _ - nv + q.1 - (kf + 1) = q.1; omega)
      · have hL := hL_spec.1.mpr (Or.inl hm)
        have hlL := (hlenL hL).trans (if_neg hm)
        by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
        · have hR := hR_spec.1.mpr (Or.inl ha)
          have hlR := (hlenR hR).trans (if_pos ha)
          have hnvR := (hnv_R hR).2 hm
          refine ⟨fun hR' q => z ⟨v₁ + q.1, by
              have hqlt : q.1 < (btW T i ⟨l.1 + 1, hR'⟩).2.length + 1 := q.2
              have hnvR' := (hnv_R hR').2 hm; change _ < nv + 1; omega⟩,
            fun _ q => if hq : q.1 < v₁ then -z ⟨q.1, by change _ < nv + 1; omega⟩ else 0,
            (fun j' (h' : pMid (i, l) = some j') =>
              (nomatch hp.symm.trans h' : obj (Sum.inl j'))),
            ?_⟩
          rw [hpm_none, sub_zero]; refine funext fun q => ?_
          have hq2 : q.1 ≤ nv := by have := q.2; change q.1 < nv + 1 at this; omega
          rw [dif_pos hR, dif_pos hL, Pi.add_apply, Pi.neg_apply]
          dsimp only [fL, btTubeFL, fR, btTubeFR]
          rw [btFL_apply, dif_neg (by change ¬ nv < (btW T i ⟨l.1 + 1, hR⟩).2.length; omega),
            btFR_apply]
          by_cases hqv : v₁ ≤ q.1
          · rw [dif_pos (by change nv - _ ≤ q.1; omega),
              show (if hq : q.1 ≤ (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length then
                if h2 : q.1 < v₁ then -z ⟨q.1, by change _ < nv + 1; omega⟩ else 0 else 0) = 0 by
                by_cases h1' : q.1 ≤ (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length
                · rw [dif_pos h1', dif_neg (by omega)]
                · rw [dif_neg h1'],
              neg_zero, add_zero]
            congr 1; exact Fin.ext (by dsimp; change v₁ + (q.1 - (nv - _)) = q.1; omega)
          · rw [dif_neg (by change ¬ nv - _ ≤ q.1; omega), dif_pos (by rw [hlL]; omega),
              dif_pos (show q.1 < v₁ by omega), zero_add, neg_neg]
        · have hnvL := hnv_L hL ha
          refine ⟨fun _ => 0,
            fun _ q => if hq : q.1 ≤ nv then -z ⟨q.1, by change _ < nv + 1; omega⟩ else 0,
            (fun j' (h' : pMid (i, l) = some j') =>
              (nomatch hp.symm.trans h' : obj (Sum.inl j'))),
            ?_⟩
          rw [hpm_none, sub_zero]; refine funext fun q => ?_
          have hq2 : q.1 ≤ nv := by have := q.2; change q.1 < nv + 1 at this; omega
          have h0R : ((if hR : l.1 + 1 < h then
              fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) 0 else 0) :
              obj (Sum.inr (sh i, l))) = 0 := by
            by_cases hR : l.1 + 1 < h
            · rw [dif_pos hR, map_zero]
            · rw [dif_neg hR]
          rw [h0R, zero_add, dif_pos hL, Pi.neg_apply]
          dsimp only [fR, btTubeFR]
          rw [btFR_apply,
            dif_pos (by change q.1 ≤ (btW T (sh i) ⟨l.1 - 1, hL_sub⟩).2.length; omega),
            dif_pos hq2, neg_neg]
    · have hpm_none : ∀ (fn : ∀ j', pMid (i, l) = some j' →
            btTubeObj K T (Sum.inr (⟨(i.1 + 1) % T.numEdges,
              Nat.mod_lt _ (btValency_spec T).1⟩, l))),
          (match hp' : pMid (i, l) with | none => 0 | some j' => fn j' hp') = 0 :=
        fun fn => by
          split
          · rfl
          · next j' h0 => exact nomatch hp.symm.trans h0
      simp only [hmn, ↓reduceIte]; rw [hpm_none, sub_zero]; rw [Pi.add_apply]
      have hq2 : q.1 ≤ nv := by have := q.2; change q.1 < nv + 1 at this; omega
      by_cases hm : kf + 1 = T.valency su.1.fst
      · have hR : l.1 + 1 < h := by
          by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd
          · exact hR_spec.1.mpr (Or.inl ha)
          · have := hgap hm (hkt_max ha); exact hR_spec.1.mpr (Or.inr (by omega))
        have hnvR := (hnv_R hR).1 hm
        rw [dif_pos hR]; dsimp only [fL, btTubeFL, fR, btTubeFR]
        rw [btFL_apply, dif_pos (by change nv < (btW T i ⟨l.1 + 1, hR⟩).2.length; omega),
          btFR_apply]
        by_cases hL : 0 < l.1
        · have hklt : kf < nu := (hL_spec.1.mp hL).resolve_left (not_not.mpr hm)
          let lSub' : Fin h := ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩
          have hlL' : (btW T (sh i) lSub').2.length = nu - (kf + 1) := by
            rw [(hL_spec.2 hL).1 hm, List.length_drop]
          rw [dif_pos hL, Pi.neg_apply, btFR_apply]
          have hok_p : ∀ m n0 : ℕ, m = nv → n0 = nu →
              (kf + 1 + q.1 ≤ nu → (btW T i ⟨l.1 + 1, hR⟩).2.length - m + q.1 ≤ n0) ∧
              (¬ kf + 1 + q.1 ≤ nu → ¬ (btW T i ⟨l.1 + 1, hR⟩).2.length - m + q.1 ≤ n0) ∧
              ((btW T i ⟨l.1 + 1, hR⟩).2.length - m + q.1 =
                n0 - (btW T (sh i) lSub').2.length + q.1) :=
            fun _ _ _ _ => ⟨fun _ => by omega, fun _ => by omega, by rw [hlL']; omega⟩
          by_cases hok : kf + 1 + q.1 ≤ nu
          · dsimp only
            rw [dif_pos ((hok_p (btW T (sh i) ⟨l.1 + 1 - 1, _⟩).2.length
                (btW T i l).2.length rfl rfl).1 hok),
              dif_pos (show q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL']; omega),
              btFL_apply,
              dif_pos (show (btW T (sh i) lSub').2.length < (btW T i l).2.length by
                change _ < nu; rw [hlL']; omega)]
            exact (congrArg₂ (· + ·) (congrArg x (Fin.ext (hok_p _ _ rfl rfl).2.2)) rfl).trans
              (add_neg_cancel _)
          · dsimp only
            rw [dif_neg ((hok_p (btW T (sh i) ⟨l.1 + 1 - 1, _⟩).2.length
                (btW T i l).2.length rfl rfl).2.1 hok),
              dif_neg (show ¬ q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL']; omega),
              neg_zero, add_zero]; rfl
        · have hkfe : kf = nu := by
            by_contra hne; exact hL (hL_spec.1.mpr (Or.inr
              (lt_of_le_of_ne (show kf ≤ nu from hkf_le) hne)))
          rw [dif_neg hL, Pi.zero_apply, add_zero,
            dif_neg (by dsimp; change ¬ _ - nv + q.1 ≤ nu; omega)]
      · have hL := hL_spec.1.mpr (Or.inl hm)
        let lSub' : Fin h := ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩
        have hlL : (btW T (sh i) lSub').2.length = nu + v₁ := by
          rw [(hL_spec.2 hL).2 hm]; simp only [List.length_append, List.length_replicate,
            List.length_cons]; have := (hval.2.1 su.1.fst).2.2; change _ = nu + v₁; omega
        rw [dif_pos hL, Pi.neg_apply]; dsimp only [fL, btTubeFL, fR, btTubeFR]; rw [btFR_apply]
        by_cases hR : l.1 + 1 < h
        · have hnvR := (hnv_R hR).2 hm
          rw [dif_pos hR, btFL_apply,
            dif_neg (by change ¬ nv < (btW T i ⟨l.1 + 1, hR⟩).2.length; omega)]
          have hqu_p : ∀ m n0 : ℕ, m = nv → n0 = nu → v₁ ≤ q.1 →
              (q.1 ≤ nu + v₁ → q.1 - (m - (btW T i ⟨l.1 + 1, hR⟩).2.length) ≤ n0) ∧
              (¬ q.1 ≤ nu + v₁ → ¬ q.1 - (m - (btW T i ⟨l.1 + 1, hR⟩).2.length) ≤ n0) ∧
              (q.1 - (m - (btW T i ⟨l.1 + 1, hR⟩).2.length) =
                q.1 - ((btW T (sh i) lSub').2.length - n0)) :=
            fun _ _ _ _ _ => ⟨fun _ => by omega, fun _ => by omega, by rw [hlL]; omega⟩
          by_cases hqv : v₁ ≤ q.1
          · rw [dif_pos (by change nv - _ ≤ q.1; omega), btFR_apply]
            by_cases hqu : q.1 ≤ nu + v₁
            · dsimp only
              rw [dif_pos ((hqu_p (btW T (sh i) ⟨l.1 + 1 - 1, _⟩).2.length
                  (btW T i l).2.length rfl rfl hqv).1 hqu),
                dif_pos (show q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL]; omega),
                btFL_apply,
                dif_neg (show ¬ (btW T (sh i) lSub').2.length < (btW T i l).2.length by
                  change ¬ _ < nu; rw [hlL]; omega),
                dif_pos (show (btW T (sh i) lSub').2.length - (btW T i l).2.length ≤ q.1 by
                  change _ - nu ≤ q.1; rw [hlL]; omega)]
              exact (congrArg₂ (· + ·)
                (congrArg x (Fin.ext (hqu_p _ _ rfl rfl hqv).2.2)) rfl).trans (add_neg_cancel _)
            · dsimp only
              rw [dif_neg ((hqu_p (btW T (sh i) ⟨l.1 + 1 - 1, _⟩).2.length
                  (btW T i l).2.length rfl rfl hqv).2.1 hqu),
                dif_neg (show ¬ q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL]; omega),
                neg_zero, add_zero]; rfl
          · rw [dif_neg (by change ¬ nv - _ ≤ q.1; omega)]
            rw [dif_pos (show q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL]; omega),
              btFL_apply,
              dif_neg (show ¬ (btW T (sh i) lSub').2.length < (btW T i l).2.length by
                change ¬ _ < nu; rw [hlL]; omega),
              dif_neg (show ¬ (btW T (sh i) lSub').2.length - (btW T i l).2.length ≤ q.1 by
                change ¬ _ - nu ≤ q.1; rw [hlL]; omega),
              neg_zero, add_zero]; rfl
        · have hna : ¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd :=
            fun ha => hR (hR_spec.1.mpr (Or.inl ha))
          have hke : kt = nu := Classical.byContradiction fun hne =>
            hR (hR_spec.1.mpr (Or.inr (by change kt ≤ nu at hkt_le; omega)))
          have hnvL : nv + (kt + 1) = nu + v₁ := (hnv_L hL hna).trans hlL
          rw [dif_neg hR, Pi.zero_apply, zero_add,
            dif_pos (show q.1 ≤ (btW T (sh i) lSub').2.length by rw [hlL]; omega),
            btFL_apply,
            dif_neg (show ¬ (btW T (sh i) lSub').2.length < nu by rw [hlL]; omega),
            dif_neg (show ¬ (btW T (sh i) lSub').2.length - nu ≤ q.1 by rw [hlL]; omega),
            neg_zero]
    · rw [hp]; dsimp only; rw [add_zero]; change _ + _ = (nu + 1) + (nv + 1)
      by_cases hR : l.1 + 1 < h <;> by_cases hL : 0 < l.1
      · have hlr := hlenR hR; have hll := hlenL hL
        rw [dif_pos hR, dif_pos hL, hlr, hll]
        rcases hnv_R hR with ⟨r1, r2⟩
        by_cases ha : kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd <;>
          by_cases hm : kf + 1 = T.valency su.1.fst
        · have hklt := (hL_spec.1.mp hL).resolve_left (not_not.mpr hm)
          have hr1 := r1 hm; rw [hlr, if_pos ha] at hr1; rw [if_pos ha, if_pos hm]; omega
        · have hr2 := r2 hm; rw [hlr, if_pos ha] at hr2; rw [if_pos ha, if_neg hm]; omega
        · have hr1 := r1 hm; rw [hlr, if_neg ha] at hr1
          have := hgap hm (hkt_max ha); rw [if_neg ha, if_pos hm]; omega
        · have hklt := (hR_spec.1.mp hR).resolve_left ha
          have hr2 := r2 hm; rw [hlr, if_neg ha] at hr2; rw [if_neg ha, if_neg hm]; omega
      · have hlr := hlenR hR; rw [dif_pos hR, dif_neg hL, add_zero, hlr]
        have hm : kf + 1 = T.valency su.1.fst := Classical.byContradiction fun h1 =>
          hL (hL_spec.1.mpr (Or.inl h1))
        have hke : kf = nu := Classical.byContradiction fun h1 =>
          hL (hL_spec.1.mpr (Or.inr (by change kf ≤ nu at hkf_le; omega)))
        have hr1 := (hnv_R hR).1 hm; rw [hlr] at hr1; split_ifs with ha
        · rw [if_pos ha] at hr1; omega
        · exact absurd (hgap hm (hkt_max ha)) (by omega)
      · have hll := hlenL hL; rw [dif_neg hR, dif_pos hL, zero_add, hll]
        have hna : ¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd :=
          fun h1 => hR (hR_spec.1.mpr (Or.inl h1))
        have hke : kt = nu := Classical.byContradiction fun h1 =>
          hR (hR_spec.1.mpr (Or.inr (by change kt ≤ nu at hkt_le; omega)))
        have hlv := hnv_L hL hna; rw [hll] at hlv; split_ifs with hm
        · exact absurd (hgap hm (hkt_max hna)) (by omega)
        · rw [if_neg hm] at hlv; omega
      · exfalso
        have hm : kf + 1 = T.valency su.1.fst := Classical.byContradiction fun h1 =>
          hL (hL_spec.1.mpr (Or.inl h1))
        have hna : ¬ kt + 1 < T.valency (btDarts T su.1 su.2 nu).snd :=
          fun h1 => hR (hR_spec.1.mpr (Or.inl h1))
        have hke : kf = nu := Classical.byContradiction fun h1 =>
          hL (hL_spec.1.mpr (Or.inr (by change kf ≤ nu at hkf_le; omega)))
        have := hgap hm (hkt_max hna); omega

private lemma splitLocal_end_range_codim (K Alg : Type u) [Field K] [Ring Alg] [Algebra K Alg]
    {V H : Type u} [AddCommGroup V] [Module K V] [Module Alg V] [IsScalarTower K Alg V]
    [FiniteDimensional K V] [AddCommGroup H] [Module K H]
    (hloc : IsSplitLocalAlg K (Module.End Alg V))
    (d2 : H →ₗ[K] Module.End Alg V)
    (hnu : ∀ p : H, ¬ IsUnit (d2 p))
    (hrd2 : ∀ g : Module.End Alg V, (¬ ∃ s : Module.End Alg V, g.comp s = LinearMap.id) →
      g ∈ LinearMap.range d2) :
    (Module.finrank K (Module.End Alg V) : ℤ) -
      (Module.finrank K (LinearMap.range d2) : ℤ) = 1 := by
  classical
  rcases hloc with ⟨hnt, J, hJid, hJnil, hJsp⟩
  let _ := hnt
  have halg_inj : ∀ c : K, algebraMap K (Module.End Alg V) c ∈ J → c = 0 :=
    fun c hc => Classical.byContradiction fun hne => by
      rcases hJnil _ hc with ⟨m, hm⟩; rw [← map_pow] at hm
      exact one_ne_zero (α := Module.End Alg V) (by
        rw [← map_one (algebraMap K (Module.End Alg V)),
          ← mul_inv_cancel₀ (pow_ne_zero m hne), map_mul, hm, zero_mul])
  have hrJ : LinearMap.range d2 = J := by
    ext g; refine ⟨fun ⟨p, hp⟩ => ?_, fun hg => hrd2 g fun ⟨s, hs⟩ => ?_⟩
    · rcases hJsp g with ⟨c, hgc⟩
      by_cases hc0 : c = 0
      · rw [hc0, map_zero, sub_zero] at hgc; exact hgc
      · exfalso
        have hnil : IsNilpotent (-(algebraMap K (Module.End Alg V) c⁻¹ *
            (g - algebraMap K (Module.End Alg V) c))) := by
          rcases hJnil _ (hJid _ hgc _).2 with ⟨m, hm⟩
          exact ⟨m, by rw [neg_pow, hm, mul_zero]⟩
        have hu : IsUnit g := by
          rw [show g = algebraMap K _ c * (1 - -(algebraMap K _ c⁻¹ *
              (g - algebraMap K _ c))) by
            rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hc0, map_one, one_mul, add_sub_cancel]]
          exact IsUnit.mul ⟨⟨algebraMap K _ c, algebraMap K _ c⁻¹,
            by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
            by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, rfl⟩
            (isUnit_one_sub_of_nilp hnil)
        exact hnu p (hp.symm ▸ hu)
    · rcases hJnil _ (hJid _ hg s).1 with ⟨m, hm⟩
      have hgs : (g * s : Module.End Alg V) = 1 := hs
      rw [hgs, one_pow] at hm; exact one_ne_zero hm
  let πJ : Module.End Alg V →ₗ[K] K :=
    { toFun := fun g => (hJsp g).choose
      map_add' := fun a b => sub_eq_zero.mp (halg_inj _ (by
        have h1 := J.sub_mem (J.add_mem (hJsp a).choose_spec (hJsp b).choose_spec)
          (hJsp (a + b)).choose_spec
        rwa [show (a - algebraMap K (Module.End Alg V) (hJsp a).choose +
              (b - algebraMap K _ (hJsp b).choose)) -
              (a + b - algebraMap K _ (hJsp (a + b)).choose) =
            algebraMap K _ ((hJsp (a + b)).choose - ((hJsp a).choose + (hJsp b).choose)) by
          simp only [map_sub, map_add]; abel] at h1))
      map_smul' := fun c a => sub_eq_zero.mp (halg_inj _ (by
        have h1 := J.sub_mem (J.smul_mem c (hJsp a).choose_spec)
          (hJsp (c • a)).choose_spec
        rwa [show c • (a - algebraMap K (Module.End Alg V) (hJsp a).choose) -
              (c • a - algebraMap K _ (hJsp (c • a)).choose) =
            algebraMap K _ ((hJsp (c • a)).choose - c • (hJsp a).choose) by
          simp only [smul_eq_mul, map_sub, map_mul, smul_sub, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, mul_smul_comm, one_mul]
          rw [smul_comm (hJsp a).choose c]; abel] at h1)) }
  have hkπ : LinearMap.ker πJ = J := Submodule.ext fun g =>
    ⟨fun h0 => by
        have h := (hJsp g).choose_spec; change (hJsp g).choose = 0 at h0
        rwa [h0, map_zero, sub_zero] at h,
     fun hg => halg_inj _ (by
        have h := J.sub_mem hg (hJsp g).choose_spec
        rwa [sub_sub_cancel] at h)⟩
  have h1 : πJ 1 = 1 := (sub_eq_zero.mp (halg_inj _ (by
    rw [map_sub, map_one]; exact (hJsp 1).choose_spec))).symm
  let _ : FiniteDimensional K (Module.End Alg V) :=
    FiniteDimensional.of_injective
      ({ toFun := fun f : Module.End Alg V => f.restrictScalars K
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Module.End Alg V →ₗ[K] (V →ₗ[K] V))
      (fun _ _ hf => LinearMap.ext fun v => LinearMap.congr_fun hf v)
  have hrπ : Module.finrank K (LinearMap.range πJ) = 1 := by
    rw [show LinearMap.range πJ = ⊤ from LinearMap.range_eq_top.mpr fun c =>
      ⟨c • 1, by rw [map_smul, h1, smul_eq_mul, mul_one]⟩,
      finrank_top, Module.finrank_self]
  have hdim := LinearMap.finrank_range_add_finrank_ker πJ
  rw [hrJ, ← hkπ]; rw [hrπ] at hdim; omega

private lemma stableMeshMatrix_row_sum {e h : ℕ} (he : 0 < e) (g : Fin e × Fin h → ℤ)
    (i i₀ : Fin e) (l : Fin h) (hsi : i₀ = ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩)
    (him_iff : ∀ a : Fin e, (a.1 + 1) % e = i₀.1 ↔ a = i) :
    (∑ w : Fin e × Fin h, g w * stableMeshMatrix e h (i₀, l) w) =
      g (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l) + g (i, l) -
      (if hR : l.1 + 1 < h then g (i, ⟨l.1 + 1, hR⟩) else 0) -
      (if 0 < l.1 then g (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
        ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩) else 0) := by
  have hsm_w : ∀ w : Fin e × Fin h, stableMeshMatrix e h (i₀, l) w =
      (if w = (i₀, l) then 1 else 0) + (if w = (i, l) then 1 else 0) -
      (if hR : l.1 + 1 < h then if w = (i, ⟨l.1 + 1, hR⟩) then 1 else 0 else 0) -
      (if hL : 0 < l.1 then if w = (i₀, ⟨l.1 - 1, by have := l.2; omega⟩) then 1 else 0 else 0) :=
    fun ⟨a, b⟩ => by
      dsimp only [stableMeshMatrix, Matrix.of_apply]
      simp only [him_iff, Prod.ext_iff]
      have t3 : (if a = i ∧ b.1 = l.1 + 1 then (1 : ℤ) else 0) =
          if hR : l.1 + 1 < h then if a = i ∧ b = ⟨l.1 + 1, hR⟩ then 1 else 0 else 0 := by
        by_cases hR : l.1 + 1 < h
        · rw [dif_pos hR]; simp only [Fin.ext_iff]
        · rw [dif_neg hR]; exact if_neg fun ⟨_, hb⟩ => hR (hb ▸ b.2)
      have t4 : (if a = i₀ ∧ b.1 + 1 = l.1 then (1 : ℤ) else 0) =
          if hL : 0 < l.1 then
            if a = i₀ ∧ b = ⟨l.1 - 1, by have := l.2; omega⟩ then 1 else 0 else 0 := by
        by_cases hL : 0 < l.1
        · rw [dif_pos hL]
          by_cases ha : a = i₀
          · simp only [ha, true_and, Fin.ext_iff]
            by_cases hb : b.1 + 1 = l.1
            · rw [if_pos hb, if_pos (by omega)]
            · rw [if_neg hb, if_neg (by omega)]
          · simp only [ha, false_and, ↓reduceIte]
        · rw [dif_neg hL]; exact if_neg fun ⟨_, _⟩ => by omega
      rw [t3, t4]
  simp_rw [hsm_w, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_if : ∀ u0 : Fin e × Fin h,
      (∑ w : Fin e × Fin h, g w * (if w = u0 then (1 : ℤ) else 0)) = g u0 := fun u0 => by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_if, hsum_if, hsi]; congr 1
  · congr 1
    by_cases hR : l.1 + 1 < h
    · simp only [hR, ↓reduceDIte]; exact hsum_if _
    · simp only [hR, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  · by_cases hL : 0 < l.1
    · simp only [hL, ↓reduceDIte, ↓reduceIte]; rw [← hsi]; exact hsum_if _
    · simp only [hL, ↓reduceDIte, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma btMesh_hom_rel {K Alg : Type u} [Field K] [Ring Alg] [Algebra K Alg]
    {e h : ℕ} (he : 0 < e) (obj : Fin e ⊕ (Fin e × Fin h) → Type u)
    (instAG : ∀ x, AddCommGroup (obj x)) (instMK : ∀ x, Module K (obj x))
    (instMA : ∀ x, Module Alg (obj x)) (instTw : ∀ x, IsScalarTower K Alg (obj x))
    (instFD : ∀ x, FiniteDimensional K (obj x))
    (hobj_loc : ∀ x, IsSplitLocalAlg K (Module.End Alg (obj x)))
    (hobj_ni : ∀ x y, Nonempty (obj x ≃ₗ[Alg] obj y) → x = y)
    (hiso_of_ret : ∀ {X Y : Type u} [AddCommGroup X] [Module Alg X]
      [AddCommGroup Y] [Module Alg Y],
      IsLocalRing (Module.End Alg X) → IsLocalRing (Module.End Alg Y) →
      ∀ (f : X →ₗ[Alg] Y) (g : Y →ₗ[Alg] X), g.comp f = LinearMap.id → Nonempty (X ≃ₗ[Alg] Y))
    (pMid : Fin e × Fin h → Option (Fin e)) (meshNeg : Fin e × Fin h → Bool)
    (fR : ∀ (i : Fin e) (l l' : Fin h), l'.1 = l.1 + 1 →
      obj (Sum.inr (i, l)) →ₗ[Alg] obj (Sum.inr (i, l')))
    (fL : ∀ (i : Fin e) (l : Fin h), 0 < l.1 →
      obj (Sum.inr (i, l)) →ₗ[Alg]
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
    (fP : ∀ (u : Fin e × Fin h) (j : Fin e), pMid u = some j →
      obj (Sum.inr u) →ₗ[Alg] obj (Sum.inl j))
    (gP : ∀ (u : Fin e × Fin h) (j : Fin e), pMid u = some j →
      obj (Sum.inl j) →ₗ[Alg] obj (Sum.inr (⟨(u.1.1 + 1) % e, Nat.mod_lt _ he⟩, u.2)))
    (hinj_all : ∀ (i : Fin e) (l : Fin h) (x : obj (Sum.inr (i, l))),
      (∀ hR : l.1 + 1 < h, fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
      (∀ hL : 0 < l.1, fL i l hL x = 0) →
      (∀ j hp, fP (i, l) j hp x = 0) → x = 0)
    (hcomp_all : ∀ (i : Fin e) (l : Fin h) (x : obj (Sum.inr (i, l))),
      (if hR : l.1 + 1 < h then
        fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
      (if hL : 0 < l.1 then
        let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
          ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
          (Nat.sub_add_cancel hL).symm (fL i l hL x)
        if meshNeg (i, l) then -w else w else 0) -
      (match hp : pMid (i, l) with
        | none => 0 | some j => gP (i, l) j hp (fP (i, l) j hp x)) = 0)
    (hexact_all : ∀ (i : Fin e) (l : Fin h)
      (yR : ∀ hl : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)))
      (yL : ∀ _ : 0 < l.1,
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
      (yP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j)),
      (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR) else 0) +
      (if hL : 0 < l.1 then
        let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
          ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
          (Nat.sub_add_cancel hL).symm (yL hL)
        if meshNeg (i, l) then -w else w else 0) -
      (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (yP j hp)) = 0 →
      ∃ x : obj (Sum.inr (i, l)),
        (∀ hR, fR i l ⟨l.1 + 1, hR⟩ rfl x = yR hR) ∧
        (∀ hL, fL i l hL x = yL hL) ∧ (∀ j hp, fP (i, l) j hp x = yP j hp))
    (hras_all : ∀ (i : Fin e) (l : Fin h) (Y : Type u) [AddCommGroup Y] [Module K Y]
      [Module Alg Y] [IsScalarTower K Alg Y] [FiniteDimensional K Y]
      (g : Y →ₗ[Alg] obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l))),
      (¬ ∃ s : obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)) →ₗ[Alg] Y,
        g.comp s = LinearMap.id) →
      ∃ (βR : ∀ hR : l.1 + 1 < h, Y →ₗ[Alg] obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))
        (βL : ∀ _ : 0 < l.1,
          Y →ₗ[Alg] obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
        (βP : ∀ j, pMid (i, l) = some j → Y →ₗ[Alg] obj (Sum.inl j)),
        ∀ z, (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (βR hR z) else 0) +
          (if hL : 0 < l.1 then
            let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
              ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
              (Nat.sub_add_cancel hL).symm (βL hL z)
            if meshNeg (i, l) then -w else w else 0) -
          (match hp : pMid (i, l) with
            | none => 0 | some j => gP (i, l) j hp (βP j hp z)) = g z)
    (hns_all : ∀ (i : Fin e) (l : Fin h)
      (yR : ∀ hR : l.1 + 1 < h,
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)) →ₗ[Alg]
          obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))
      (yL : ∀ _ : 0 < l.1,
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)) →ₗ[Alg]
          obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
      (yP : ∀ j, pMid (i, l) = some j →
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)) →ₗ[Alg] obj (Sum.inl j)),
      ¬ ∀ z, (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR z) else 0) +
        (if hL : 0 < l.1 then
          let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
            (Nat.sub_add_cancel hL).symm (yL hL z)
          if meshNeg (i, l) then -w else w else 0) -
        (match hp : pMid (i, l) with
          | none => 0 | some j => gP (i, l) j hp (yP j hp z)) = z)
    (x : Fin e ⊕ (Fin e × Fin h)) (u : Fin e × Fin h) :
    let _ := instAG; let _ := instMK; let _ := instMA
    let cfn (a b : Fin e ⊕ (Fin e × Fin h)) : ℤ := (Module.finrank K (obj a →ₗ[Alg] obj b) : ℤ)
    (∑ j : Fin e, cfn x (Sum.inl j) *
      (if pMid (⟨(u.1.1 + e - 1) % e, Nat.mod_lt _ he⟩, u.2) = some j then -1 else 0)) +
    (∑ w : Fin e × Fin h, cfn x (Sum.inr w) * stableMeshMatrix e h u w) =
    if x = Sum.inr u then 1 else 0 := by
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
  let im1 : Fin e → Fin e := fun i => ⟨(i.1 + e - 1) % e, Nat.mod_lt _ he⟩
  have him1 : ∀ i : Fin e, sh (im1 i) = i := fun i => Fin.ext (by
    dsimp only [sh, im1]; rw [Nat.mod_add_mod, show i.1 + e - 1 + 1 = i.1 + e by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  let pCol : Matrix (Fin e) (Fin e × Fin h) ℤ := fun j v =>
    if pMid (im1 v.1, v.2) = some j then -1 else 0
  let cfn (a b : Fin e ⊕ (Fin e × Fin h)) : ℤ := (Module.finrank K (obj a →ₗ[Alg] obj b) : ℤ)
  have hhom_fd : ∀ a b, FiniteDimensional K (obj a →ₗ[Alg] obj b) := fun a b =>
    Module.Finite.of_injective
      ({ toFun := fun f => f.restrictScalars K
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        (obj a →ₗ[Alg] obj b) →ₗ[K] (obj a →ₗ[K] obj b))
      fun _ _ h => LinearMap.ext fun z => LinearMap.congr_fun h z
  let _ := hhom_fd
  rcases u with ⟨i₀, l⟩
  let i := im1 i₀; have hsi : sh i = i₀ := him1 i₀
  have hinj := hinj_all i l; have hcomp := hcomp_all i l
  have hexact := hexact_all i l; have hras := hras_all i l; have hns_hom := hns_all i l
  let TR := ∀ hR : PLift (l.1 + 1 < h), obj (Sum.inr (i, ⟨l.1 + 1, hR.1⟩))
  let lSub : Fin h := ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩
  let TL := ∀ _ : PLift (0 < l.1), obj (Sum.inr (sh i, lSub))
  let TP := ∀ j : Fin e, ∀ _ : PLift (pMid (i, l) = some j), obj (Sum.inl j)
  let _ := instAG (Sum.inr (sh i, lSub))
  let _ := instMK (Sum.inr (sh i, lSub))
  let _ := instMA (Sum.inr (sh i, lSub))
  let _ := instTw (Sum.inr (sh i, lSub))
  let HR := obj x →ₗ[Alg] TR; let HL := obj x →ₗ[Alg] TL; let HP := obj x →ₗ[Alg] TP
  have hfR_d : FiniteDimensional K HR ∧ (Module.finrank K HR : ℤ) =
      if hR : l.1 + 1 < h then cfn x (Sum.inr (i, ⟨l.1 + 1, hR⟩)) else 0 := by
    by_cases hR : l.1 + 1 < h
    · let eq : HR ≃ₗ[K] (obj x →ₗ[Alg] obj (Sum.inr (i, ⟨l.1 + 1, hR⟩))) :=
        { toFun := fun f => (LinearMap.proj (PLift.up hR)).comp f
          invFun := fun f =>
            { toFun := fun a _ => f a
              map_add' := fun u v => funext fun _ => map_add f u v
              map_smul' := fun r u => funext fun _ => map_smul f r u }
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ⟨Module.Finite.equiv eq.symm, by rw [dif_pos hR, LinearEquiv.finrank_eq eq]⟩
    · have : Subsingleton HR := ⟨fun _ _ => LinearMap.ext fun _ => funext fun h' =>
        absurd h'.1 hR⟩
      exact ⟨inferInstance, by rw [dif_neg hR, Module.finrank_zero_of_subsingleton]; rfl⟩
  have hfL_d : FiniteDimensional K HL ∧ (Module.finrank K HL : ℤ) =
      if hL : 0 < l.1 then cfn x (Sum.inr (sh i, lSub)) else 0 := by
    by_cases hL : 0 < l.1
    · let eq : HL ≃ₗ[K] (obj x →ₗ[Alg] obj (Sum.inr (sh i, lSub))) :=
        { toFun := fun f => (LinearMap.proj (PLift.up hL)).comp f
          invFun := fun f =>
            { toFun := fun a _ => f a
              map_add' := fun u v => funext fun _ => map_add f u v
              map_smul' := fun r u => funext fun _ => map_smul f r u }
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ⟨Module.Finite.equiv eq.symm, by rw [dif_pos hL, LinearEquiv.finrank_eq eq]⟩
    · have : Subsingleton HL := ⟨fun _ _ => LinearMap.ext fun _ => funext fun h' =>
        absurd h'.1 hL⟩
      exact ⟨inferInstance, by rw [dif_neg hL, Module.finrank_zero_of_subsingleton]; rfl⟩
  have hfP_d : FiniteDimensional K HP ∧ (Module.finrank K HP : ℤ) =
      match pMid (i, l) with | none => 0 | some j => cfn x (Sum.inl j) := by
    have hpo : ∃ o, pMid (i, l) = o := ⟨_, rfl⟩
    rcases hpo with ⟨_ | j, hp⟩
    · have : Subsingleton HP := ⟨fun _ _ => LinearMap.ext fun _ => funext fun _ =>
        funext fun h' => nomatch hp.symm.trans h'.1⟩
      exact ⟨inferInstance, by
        rw [Module.finrank_zero_of_subsingleton]; simp only [hp, Nat.cast_zero]⟩
    · let eq : HP ≃ₗ[K] (obj x →ₗ[Alg] obj (Sum.inl j)) :=
        { toFun := fun f => (LinearMap.proj (PLift.up hp)).comp ((LinearMap.proj j).comp f)
          invFun := fun f =>
            { toFun := fun a _ hp' => Option.some.inj (hp.symm.trans hp'.1) ▸ f a
              map_add' := fun u v => funext fun _ => funext fun hp' => by
                cases Option.some.inj (hp.symm.trans hp'.1); exact map_add f u v
              map_smul' := fun r u => funext fun _ => funext fun hp' => by
                cases Option.some.inj (hp.symm.trans hp'.1); exact map_smul f r u }
          left_inv := fun _ => LinearMap.ext fun _ => funext fun _ => funext fun hp' => by
            cases Option.some.inj (hp.symm.trans hp'.1); rfl
          right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ⟨Module.Finite.equiv eq.symm,
        by rw [LinearEquiv.finrank_eq eq]; simp only [hp]; rfl⟩
  let _ := hfR_d.1; let _ := hfL_d.1; let _ := hfP_d.1
  let Hmid := HR × HL × HP
  let d1 : (obj x →ₗ[Alg] obj (Sum.inr (i, l))) →ₗ[K] Hmid :=
    { toFun := fun φ =>
        ({ toFun := fun a hR => fR i l ⟨l.1 + 1, hR.1⟩ rfl (φ a)
           map_add' := fun u v => funext fun hR => by
             rw [map_add]; exact map_add (fR i l ⟨l.1 + 1, hR.1⟩ rfl) (φ u) (φ v)
           map_smul' := fun r u => funext fun hR => by
             change fR i l ⟨l.1 + 1, hR.1⟩ rfl (φ (r • u)) = r • fR i l ⟨l.1 + 1, hR.1⟩ rfl (φ u)
             rw [φ.map_smul]; exact (fR i l ⟨l.1 + 1, hR.1⟩ rfl).map_smul r (φ u) },
         { toFun := fun a hL => fL i l hL.1 (φ a)
           map_add' := fun u v => funext fun hL => by
             rw [map_add]; exact map_add (fL i l hL.1) (φ u) (φ v)
           map_smul' := fun r u => funext fun hL => by
             change fL i l hL.1 (φ (r • u)) = r • fL i l hL.1 (φ u)
             rw [φ.map_smul]; exact (fL i l hL.1).map_smul r (φ u) },
         { toFun := fun a j hp => fP (i, l) j hp.1 (φ a)
           map_add' := fun u v => funext fun j => funext fun hp => by
             rw [map_add]; exact map_add (fP (i, l) j hp.1) (φ u) (φ v)
           map_smul' := fun r u => funext fun j => funext fun hp => by
             change fP (i, l) j hp.1 (φ (r • u)) = r • fP (i, l) j hp.1 (φ u)
             rw [φ.map_smul]; exact (fP (i, l) j hp.1).map_smul r (φ u) })
      map_add' := fun u v =>
        Prod.ext (LinearMap.ext fun a => funext fun hR =>
          map_add (fR i l ⟨l.1 + 1, hR.1⟩ rfl) (u a) (v a))
        (Prod.ext (LinearMap.ext fun a => funext fun hL =>
            map_add (fL i l hL.1) (u a) (v a))
          (LinearMap.ext fun a => funext fun j => funext fun hp =>
            map_add (fP (i, l) j hp.1) (u a) (v a)))
      map_smul' := fun r u => Prod.ext
        (LinearMap.ext fun a => funext fun hR =>
          LinearMap.map_smul_of_tower (fR i l ⟨l.1 + 1, hR.1⟩ rfl) r (u a))
        (Prod.ext
          (LinearMap.ext fun a => funext fun hL =>
            LinearMap.map_smul_of_tower (fL i l hL.1) r (u a))
          (LinearMap.ext fun a => funext fun j => funext fun hp =>
            LinearMap.map_smul_of_tower (fP (i, l) j hp.1) r (u a))) }
  let d2 : Hmid →ₗ[K] (obj x →ₗ[Alg] obj (Sum.inr (sh i, l))) :=
    { toFun := fun p =>
        { toFun := fun a =>
            (if hR : l.1 + 1 < h then
              fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (p.1 a ⟨hR⟩) else 0) +
            (if hL : 0 < l.1 then
              let w := fR (sh i) lSub l (Nat.sub_add_cancel hL).symm (p.2.1 a ⟨hL⟩)
              if meshNeg (i, l) then -w else w else 0) -
            (match hp : pMid (i, l) with
              | none => 0 | some j => gP (i, l) j hp (p.2.2 a j ⟨hp⟩))
          map_add' := fun a₁ a₂ => by
            simp only [map_add]
            suffices ∀ (r1 r2 l1 l2 p1 p2 : obj (Sum.inr (sh i, l))),
                (r1 + r2) + (l1 + l2) - (p1 + p2) = (r1 + l1 - p1) + (r2 + l2 - p2) by
              refine Eq.trans ?_ (this _ _ _ _ _ _); congr 1
              · congr 1
                · by_cases hR : l.1 + 1 < h
                  · rw [dif_pos hR, dif_pos hR, dif_pos hR]
                    exact map_add (fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)) (p.1 a₁ ⟨hR⟩) (p.1 a₂ ⟨hR⟩)
                  · rw [dif_neg hR, dif_neg hR, dif_neg hR, add_zero]
                · by_cases hL : 0 < l.1
                  · rw [dif_pos hL, dif_pos hL, dif_pos hL]
                    have hm0 := map_add (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm)
                      (p.2.1 a₁ ⟨hL⟩) (p.2.1 a₂ ⟨hL⟩)
                    by_cases hm : meshNeg (i, l) = true <;> simp only [hm, ↓reduceIte]
                    · exact (congrArg Neg.neg hm0).trans (neg_add _ _)
                    · exact hm0
                  · rw [dif_neg hL, dif_neg hL, dif_neg hL, add_zero]
              · split
                · exact (add_zero 0).symm
                · next j hp =>
                  exact map_add (gP (i, l) j hp) (p.2.2 _ j ⟨hp⟩) (p.2.2 _ j ⟨hp⟩)
            intros; abel
          map_smul' := fun r u => by
            dsimp only [RingHom.id_apply]; rw [smul_sub, smul_add]; congr 1
            · congr 1
              · by_cases hR : l.1 + 1 < h
                · rw [dif_pos hR, dif_pos hR, map_smul p.1]
                  exact map_smul (fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)) r (p.1 u ⟨hR⟩)
                · rw [dif_neg hR, dif_neg hR, smul_zero]
              · by_cases hL : 0 < l.1
                · rw [dif_pos hL, dif_pos hL, map_smul p.2.1]
                  have hm0 := map_smul (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm)
                    r (p.2.1 u ⟨hL⟩)
                  by_cases hm : meshNeg (i, l) = true <;> simp only [hm, ↓reduceIte]
                  · exact (congrArg Neg.neg hm0).trans (smul_neg _ _).symm
                  · exact hm0
                · rw [dif_neg hL, dif_neg hL, smul_zero]
            · split
              · exact (smul_zero r).symm
              · next j hp =>
                rw [map_smul p.2.2]; exact map_smul (gP (i, l) j hp) r (p.2.2 u j ⟨hp⟩) }
      map_add' := fun p₁ p₂ => LinearMap.ext fun a => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        suffices ∀ (r1 r2 l1 l2 p1 p2 : obj (Sum.inr (sh i, l))),
            (r1 + r2) + (l1 + l2) - (p1 + p2) = (r1 + l1 - p1) + (r2 + l2 - p2) by
          refine Eq.trans ?_ (this _ _ _ _ _ _); congr 1
          · congr 1
            · by_cases hR : l.1 + 1 < h
              · rw [dif_pos hR, dif_pos hR, dif_pos hR]
                exact map_add (fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _))
                  (p₁.1 a ⟨hR⟩) (p₂.1 a ⟨hR⟩)
              · rw [dif_neg hR, dif_neg hR, dif_neg hR, add_zero]
            · by_cases hL : 0 < l.1
              · rw [dif_pos hL, dif_pos hL, dif_pos hL]
                have hm0 := map_add (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm)
                  (p₁.2.1 a ⟨hL⟩) (p₂.2.1 a ⟨hL⟩)
                by_cases hm : meshNeg (i, l) = true <;> simp only [hm, ↓reduceIte]
                · exact (congrArg Neg.neg hm0).trans (neg_add _ _)
                · exact hm0
              · rw [dif_neg hL, dif_neg hL, dif_neg hL, add_zero]
          · split
            · exact (add_zero 0).symm
            · next j hp =>
              exact map_add (gP (i, l) j hp) (p₁.2.2 a j ⟨hp⟩) (p₂.2.2 a j ⟨hp⟩)
        intros; abel
      map_smul' := fun r p => LinearMap.ext fun a => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        simp only [smul_sub, smul_add]; congr 1
        · congr 1
          · by_cases hR : l.1 + 1 < h
            · rw [dif_pos hR, dif_pos hR]
              exact LinearMap.map_smul_of_tower (fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _))
                r (p.1 a ⟨hR⟩)
            · rw [dif_neg hR, dif_neg hR, smul_zero]
          · by_cases hL : 0 < l.1
            · rw [dif_pos hL, dif_pos hL]
              have hm0 := LinearMap.map_smul_of_tower
                (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm) r (p.2.1 a ⟨hL⟩)
              by_cases hm : meshNeg (i, l) = true <;> simp only [hm, ↓reduceIte]
              · exact (congrArg Neg.neg hm0).trans (smul_neg _ _).symm
              · exact hm0
            · rw [dif_neg hL, dif_neg hL, smul_zero]
        · split
          · exact (smul_zero r).symm
          · next j hp =>
            exact LinearMap.map_smul_of_tower (gP (i, l) j hp) r (p.2.2 a j ⟨hp⟩) }
  have hd1_inj : Function.Injective d1 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro φ hφ; ext a
    exact hinj (φ a)
      (fun hR => congrFun (LinearMap.congr_fun (congrArg Prod.fst hφ) a) ⟨hR⟩)
      (fun hL => congrFun (LinearMap.congr_fun (congrArg (fun p => p.2.1) hφ) a) ⟨hL⟩)
      (fun j hp => congrFun (congrFun (LinearMap.congr_fun
        (congrArg (fun p => p.2.2) hφ) a) j) ⟨hp⟩)
  have hkd2 : LinearMap.ker d2 = LinearMap.range d1 := by
    ext ⟨pR, pL, pP⟩; refine ⟨fun h0 => ?_, fun ⟨φ, hφ⟩ => by
      rw [← hφ]; exact LinearMap.ext fun a => hcomp (φ a)⟩
    choose fn hfn using fun a => hexact (fun hR => pR a ⟨hR⟩) (fun hL => pL a ⟨hL⟩)
      (fun j hp => pP a j ⟨hp⟩) (LinearMap.congr_fun h0 a)
    exact ⟨{ toFun := fn
             map_add' := fun u v => sub_eq_zero.mp <| hinj (fn (u + v) - (fn u + fn v))
               (fun hR => by rw [map_sub, map_add, (hfn _).1 hR, (hfn _).1 hR, (hfn _).1 hR,
                                 map_add pR]; exact sub_self _)
               (fun hL => by rw [map_sub, map_add, (hfn _).2.1 hL, (hfn _).2.1 hL,
                                 (hfn _).2.1 hL, map_add pL]; exact sub_self _)
               (fun j hp => by rw [map_sub, map_add, (hfn _).2.2 j hp, (hfn _).2.2 j hp,
                                   (hfn _).2.2 j hp, map_add pP]; exact sub_self _)
             map_smul' := fun r u => sub_eq_zero.mp <| hinj (fn (r • u) - r • fn u)
               (fun hR => by rw [map_sub, map_smul, (hfn _).1 hR, (hfn _).1 hR, map_smul pR]
                             exact sub_self _)
               (fun hL => by rw [map_sub, map_smul, (hfn _).2.1 hL, (hfn _).2.1 hL, map_smul pL]
                             exact sub_self _)
               (fun j hp => by rw [map_sub, map_smul, (hfn _).2.2 j hp, (hfn _).2.2 j hp,
                                   map_smul pP]; exact sub_self _) },
      Prod.ext (LinearMap.ext fun a => funext fun ⟨hR⟩ => (hfn a).1 hR)
        (Prod.ext (LinearMap.ext fun a => funext fun ⟨hL⟩ => (hfn a).2.1 hL)
          (LinearMap.ext fun a => funext fun j => funext fun ⟨hp⟩ => (hfn a).2.2 j hp))⟩
  have hrd2 : ∀ g : obj x →ₗ[Alg] obj (Sum.inr (sh i, l)),
      (¬ ∃ s : obj (Sum.inr (sh i, l)) →ₗ[Alg] obj x, g.comp s = LinearMap.id) →
      g ∈ LinearMap.range d2 := fun g hns => by
    rcases hras (obj x) g hns with ⟨βR, βL, βP, hβ⟩
    exact ⟨({ toFun := fun a hR => βR hR.1 a
              map_add' := fun u v => funext fun hR => map_add (βR hR.1) u v
              map_smul' := fun r u => funext fun hR => map_smul (βR hR.1) r u },
            { toFun := fun a hL => βL hL.1 a
              map_add' := fun u v => funext fun hL => map_add (βL hL.1) u v
              map_smul' := fun r u => funext fun hL => map_smul (βL hL.1) r u },
            { toFun := fun a j hp => βP j hp.1 a
              map_add' := fun u v => funext fun j => funext fun hp => map_add (βP j hp.1) u v
              map_smul' := fun r u => funext fun j => funext fun hp =>
                map_smul (βP j hp.1) r u }),
      LinearMap.ext hβ⟩
  have hcodim : cfn x (Sum.inr (sh i, l)) - (Module.finrank K (LinearMap.range d2) : ℤ) =
      if x = Sum.inr (sh i, l) then 1 else 0 := by
    by_cases hxv : x = Sum.inr (sh i, l)
    · subst hxv; rw [if_pos rfl]
      exact splitLocal_end_range_codim K Alg (hobj_loc (Sum.inr (sh i, l))) d2
        (fun p ⟨u, hu⟩ => hns_hom
          (fun hR => (LinearMap.proj (PLift.up hR)).comp (p.1.comp u.inv))
          (fun hL => (LinearMap.proj (PLift.up hL)).comp (p.2.1.comp u.inv))
          (fun j hj => (LinearMap.proj (PLift.up hj)).comp
            ((LinearMap.proj j).comp (p.2.2.comp u.inv)))
          fun z => (LinearMap.congr_fun hu.symm (u.inv z)).trans
            (LinearMap.congr_fun u.val_inv z))
        hrd2
    · rw [if_neg hxv, show LinearMap.range d2 = ⊤ from LinearMap.range_eq_top.mpr fun g =>
        hrd2 g fun ⟨s, hs⟩ => hxv (hobj_ni (Sum.inr (sh i, l)) x
          (hiso_of_ret (isSplitLocalAlg_isLocalRing (hobj_loc _))
      (isSplitLocalAlg_isLocalRing (hobj_loc x)) s g hs)).symm,
        finrank_top]; exact sub_self _
  have hrk := LinearMap.finrank_range_add_finrank_ker d2
  rw [hkd2, LinearMap.finrank_range_of_inj hd1_inj, Module.finrank_prod,
    Module.finrank_prod] at hrk
  have hmid_z : (Module.finrank K HR : ℤ) + (Module.finrank K HL : ℤ) +
      (Module.finrank K HP : ℤ) = (Module.finrank K (LinearMap.range d2) : ℤ) +
      cfn x (Sum.inr (i, l)) := by dsimp [cfn]; omega
  rw [hfR_d.2, hfL_d.2, hfP_d.2] at hmid_z
  have hp_s : (∑ j : Fin e, cfn x (Sum.inl j) * pCol j (i₀, l)) =
      -(match pMid (i, l) with | none => 0 | some j => cfn x (Sum.inl j)) := by
    change (∑ j, cfn x (Sum.inl j) * (if pMid (i, l) = some j then -1 else 0)) = _
    cases pMid (i, l) <;> simp
  have him_iff : ∀ a : Fin e, (a.1 + 1) % e = i₀.1 ↔ a = i := fun a =>
    ⟨fun ha => Fin.ext (by
      dsimp only [i, im1]
      rw [← ha, show (a.1 + 1) % e + e - 1 = (a.1 + 1) % e + (e - 1) by omega,
        Nat.mod_add_mod, add_assoc, show 1 + (e - 1) = e by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.2]),
     fun ha => ha ▸ congrArg Fin.val hsi⟩
  have hw_s := stableMeshMatrix_row_sum he (fun w => cfn x (Sum.inr w)) i i₀ l hsi.symm him_iff
  change (∑ j : Fin e, cfn x (Sum.inl j) * pCol j (i₀, l)) +
      (∑ w : Fin e × Fin h, cfn x (Sum.inr w) * stableMeshMatrix e h (i₀, l) w) =
    if x = Sum.inr (i₀, l) then 1 else 0
  dsimp only [lSub] at hmid_z
  rw [hp_s, hw_s, show (i₀, l) = (sh i, l) from Prod.ext hsi.symm rfl, ← hcodim]
  dsimp only [sh] at hmid_z ⊢
  by_cases hL0 : 0 < l.1
  · rw [dif_pos hL0] at hmid_z; rw [if_pos hL0]; omega
  · rw [dif_neg hL0] at hmid_z; rw [if_neg hL0]; omega

private lemma btTube_decomp {K Alg : Type u} [Field K] [Ring Alg] [Algebra K Alg]
    {e h : ℕ} (he : 0 < e) (obj : Fin e ⊕ (Fin e × Fin h) → Type u)
    (instAG : ∀ x, AddCommGroup (obj x)) (instMK : ∀ x, Module K (obj x))
    (instMA : ∀ x, Module Alg (obj x)) (instTw : ∀ x, IsScalarTower K Alg (obj x))
    (instFD : ∀ x, FiniteDimensional K (obj x))
    (hobj_loc : ∀ x, IsSplitLocalAlg K (Module.End Alg (obj x)))
    (hobj_ni : ∀ x y, Nonempty (obj x ≃ₗ[Alg] obj y) → x = y)
    (hobj_pos : ∀ x, 0 < Module.finrank K (obj x))
    (pMid : Fin e × Fin h → Option (Fin e))
    (fR : ∀ (i : Fin e) (l l' : Fin h), l'.1 = l.1 + 1 →
      obj (Sum.inr (i, l)) →ₗ[Alg] obj (Sum.inr (i, l')))
    (fL : ∀ (i : Fin e) (l : Fin h), 0 < l.1 →
      obj (Sum.inr (i, l)) →ₗ[Alg]
        obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
    (fP : ∀ (u : Fin e × Fin h) (j : Fin e), pMid u = some j →
      obj (Sum.inr u) →ₗ[Alg] obj (Sum.inl j))
    (hlas_tube : ∀ (i : Fin e) (l : Fin h) (Y : Type u) [AddCommGroup Y] [Module K Y]
      [Module Alg Y] [IsScalarTower K Alg Y] [FiniteDimensional K Y]
      (g : obj (Sum.inr (i, l)) →ₗ[Alg] Y),
      (¬ ∃ r : Y →ₗ[Alg] obj (Sum.inr (i, l)), r.comp g = LinearMap.id) →
      ∃ (αR : ∀ hR : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)) →ₗ[Alg] Y)
        (αL : ∀ _ : 0 < l.1,
          obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)) →ₗ[Alg] Y)
        (αP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j) →ₗ[Alg] Y),
        ∀ x, (if hR : l.1 + 1 < h then αR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
          (if hL : 0 < l.1 then αL hL (fL i l hL x) else 0) +
          (match hp : pMid (i, l) with
            | none => 0 | some j => αP j hp (fP (i, l) j hp x)) = g x)
    (hradProj_all : ∀ j : Fin e, ∃ (u : Fin e × Fin h)
      (π : obj (Sum.inl j) →ₗ[Alg] obj (Sum.inr u)),
      Function.Surjective π ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module Alg Y]
        [IsScalarTower K Alg Y] [FiniteDimensional K Y] (g : obj (Sum.inl j) →ₗ[Alg] Y),
        (¬ ∃ r : Y →ₗ[Alg] obj (Sum.inl j), r.comp g = LinearMap.id) →
        ∃ f : obj (Sum.inr u) →ₗ[Alg] Y, f.comp π = g)
    (hP_cov : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module Alg M]
      [IsScalarTower K Alg M] [FiniteDimensional K M],
      ∃ (k : ℕ) (js : Fin k → Fin e) (π : (∀ a : Fin k, obj (Sum.inl (js a))) →ₗ[Alg] M),
        Function.Surjective π)
    (M : Type u) [AddCommGroup M] [Module K M] [Module Alg M]
    [IsScalarTower K Alg M] [FiniteDimensional K M] :
    ∃ (N : ℕ) (idx : Fin N → Fin e ⊕ (Fin e × Fin h)),
      Nonempty (M ≃ₗ[Alg] ∀ a : Fin N, obj (idx a)) := by
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
  let eqI : Fin (e + e * h) ≃ Fin e ⊕ (Fin e × Fin h) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let castHom : ∀ {a b a' b'}, a = a' → b = b' →
      (obj a →ₗ[Alg] obj b) → (obj a' →ₗ[Alg] obj b') :=
    by rintro _ _ _ _ rfl rfl f; exact f
  have hcast_g : ∀ {t x} (hx : eqI t = x) {Y : Type u} [AddCommGroup Y] [Module K Y]
      [Module Alg Y] (g : obj (eqI t) →ₗ[Alg] Y),
      (¬ ∃ r : Y →ₗ[Alg] obj (eqI t), r.comp g = LinearMap.id) →
      ∃ g' : obj x →ₗ[Alg] Y, (¬ ∃ r : Y →ₗ[Alg] obj x, r.comp g' = LinearMap.id) ∧
        ∀ z, g' (castHom rfl hx LinearMap.id z) = g z := by
    rintro t _ rfl Y _ _ _ g hnr; exact ⟨g, hnr, fun _ => rfl⟩
  have hcc : ∀ {Y : Type u} [AddCommGroup Y] [Module K Y] [Module Alg Y]
      {a a' b b'} (ha : a = a') (hc : b' = b) (fb : obj b →ₗ[Alg] Y)
      (fab : obj a →ₗ[Alg] obj b) (z : obj a'),
      fb (castHom rfl hc LinearMap.id (castHom ha hc.symm fab z)) =
        fb (fab (castHom rfl ha.symm LinearMap.id z)) := by
    rintro Y _ _ _ _ _ _ _ rfl rfl _ _ _; rfl
  have hnz : ∀ (N : Type u) [AddCommGroup N] [Module K N] [Module Alg N]
      [IsScalarTower K Alg N] [FiniteDimensional K N],
      0 < Module.finrank K N → ∃ (t : Fin (e + e * h)) (g : obj (eqI t) →ₗ[Alg] N), g ≠ 0 := by
    intro N _ _ _ _ _ hNpos
    have hne0 : ∃ y : N, y ≠ 0 := by
      by_contra hall
      have hz : ∀ y : N, y = 0 := fun y => Classical.byContradiction fun h => hall ⟨y, h⟩
      have : Subsingleton N := ⟨fun a b => (hz a).trans (hz b).symm⟩
      exact (ne_of_gt hNpos) Module.finrank_zero_of_subsingleton
    rcases hP_cov N with ⟨k, js, π, hπ⟩
    by_contra hall
    have h0 : ∀ a : Fin k, ∀ v : obj (Sum.inl (js a)), π (Pi.single a v) = 0 := fun a v => by
      let t := eqI.symm (Sum.inl (js a))
      have ht : eqI t = Sum.inl (js a) := eqI.apply_symm_apply _
      let ga : obj (eqI t) →ₗ[Alg] N :=
        π.comp ((LinearMap.single Alg (fun b => obj (Sum.inl (js b))) a).comp
          (castHom rfl ht LinearMap.id))
      have hga0 : ga = 0 := Classical.byContradiction fun hne => hall ⟨t, ga, hne⟩
      have := LinearMap.congr_fun hga0 (castHom rfl ht.symm LinearMap.id v)
      have hid : ∀ {a b} (p : a = b) (w : obj b),
          castHom rfl p LinearMap.id (castHom rfl p.symm LinearMap.id w) = w := by
        rintro _ _ rfl _; rfl
      dsimp only [ga, LinearMap.comp_apply] at this
      rwa [hid ht v, LinearMap.single_apply] at this
    rcases hne0 with ⟨y, hy⟩; rcases hπ y with ⟨w, rfl⟩
    apply hy; rw [show w = ∑ a, Pi.single a (w a) by ext a; simp, map_sum]
    exact Finset.sum_eq_zero fun a _ => h0 a (w a)
  rcases auslander_component_decomp (K := K) (B := Alg) (obj := fun t => obj (eqI t))
    (fun t => hobj_loc (eqI t))
    (fun t₁ t₂ h => eqI.injective (hobj_ni _ _ h))
    (fun t => hobj_pos (eqI t))
    hnz
    (fun t => by
      have hxt : ∃ z, eqI t = z := ⟨eqI t, rfl⟩
      rcases hxt with ⟨j | ⟨i, l⟩, hx⟩
      · rcases hradProj_all j with ⟨u, π, _, hlas⟩
        have hu' : eqI (eqI.symm (Sum.inr u)) = Sum.inr u := eqI.apply_symm_apply _
        refine ⟨1, fun _ => eqI.symm (Sum.inr u), fun _ => castHom hx.symm hu'.symm π,
          ⟨fun _ he => (by cases hx.symm.trans ((congrArg eqI he).trans hu')),
           fun Y _ _ _ _ _ g hnr => ?_⟩⟩
        rcases hcast_g hx g hnr with ⟨g', hnr', hg'⟩
        rcases hlas Y g' hnr' with ⟨f, hf⟩
        refine ⟨fun _ => f.comp (castHom rfl hu' LinearMap.id), fun x => ?_⟩
        rw [Fin.sum_univ_one]
        exact (hcc hx.symm hu' f π x).trans ((LinearMap.congr_fun hf _).trans (hg' x))
      · let lR : List (Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) :=
          if hR : l.1 + 1 < h then [⟨Sum.inr (i, ⟨l.1 + 1, hR⟩), fR i l ⟨l.1 + 1, hR⟩ rfl⟩] else []
        let lL : List (Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) :=
          if hL : 0 < l.1 then
            [⟨Sum.inr (sh i, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩), fL i l hL⟩]
          else []
        let lP : List (Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) :=
          match hp : pMid (i, l) with | none => [] | some j => [⟨Sum.inl j, fP (i, l) j hp⟩]
        let ops := lR ++ lL ++ lP
        have hne_ops : ∀ p ∈ ops, p.1 ≠ Sum.inr (i, l) := fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · dsimp only [lR] at hp; split_ifs at hp
              · cases List.mem_singleton.mp hp; intro he
                have := congrArg (fun q => q.2.1) (Sum.inr.inj he); dsimp only at this; omega
              · cases hp
            · dsimp only [lL] at hp; split_ifs at hp
              · cases List.mem_singleton.mp hp; intro he
                have := congrArg (fun q => q.2.1) (Sum.inr.inj he); dsimp only at this; omega
              · cases hp
          · dsimp only [lP] at hp; split at hp
            · cases hp
            · simp only [List.mem_singleton] at hp; subst hp; simp
        refine ⟨ops.length, fun s => eqI.symm (ops[s.1]'s.2).1,
          fun s => castHom hx.symm (eqI.apply_symm_apply _).symm (ops[s.1]'s.2).2,
          fun s he => hne_ops _ (List.getElem_mem s.2)
            (by have := congrArg eqI he.symm; rwa [hx, eqI.apply_symm_apply] at this),
          fun Y _ _ _ _ _ g hnr => ?_⟩
        rcases hcast_g hx g hnr with ⟨g', hnr', hg'⟩
        rcases hlas_tube i l Y g' hnr' with ⟨αR, αL, αP, hα⟩
        have happ : ∀ (l₁ l₂ : List (Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y))
            (v₁ v₂ : obj (Sum.inr (i, l)) → Y),
            (∃ f₁ : ∀ s : Fin l₁.length, obj (l₁[s.1]'s.2).1 →ₗ[Alg] Y,
              ∀ x, ∑ s, f₁ s ((l₁[s.1]'s.2).2 x) = v₁ x) →
            (∃ f₂ : ∀ s : Fin l₂.length, obj (l₂[s.1]'s.2).1 →ₗ[Alg] Y,
              ∀ x, ∑ s, f₂ s ((l₂[s.1]'s.2).2 x) = v₂ x) →
            ∃ f : ∀ s : Fin (l₁ ++ l₂).length, obj ((l₁ ++ l₂)[s.1]'s.2).1 →ₗ[Alg] Y,
              ∀ x, ∑ s, f s (((l₁ ++ l₂)[s.1]'s.2).2 x) = v₁ x + v₂ x := by
          rintro l₁ l₂ v₁ v₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
          have h1 : ∀ s : Fin l₁.length, (l₁ ++ l₂)[s.1]'(by simp; omega) = l₁[s.1]'s.2 :=
            fun s => List.getElem_append_left s.2
          have h2 : ∀ s : Fin l₂.length,
              (l₁ ++ l₂)[l₁.length + s.1]'(by simp) = l₂[s.1]'s.2 :=
            fun s => by simp
          have hvp : ∀ (p q : Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) (hpq : p = q)
              (fq : obj q.1 →ₗ[Alg] Y) x,
              fq (castHom rfl (congrArg Sigma.fst hpq) LinearMap.id (p.2 x)) = fq (q.2 x) := by
            rintro _ _ rfl _ _; rfl
          let fn12 : ∀ s : Fin (l₁ ++ l₂).length, obj ((l₁ ++ l₂)[s.1]'s.2).1 →ₗ[Alg] Y :=
            fun s =>
              if hs : s.1 < l₁.length then
                (f₁ ⟨s.1, hs⟩).comp (castHom rfl (congrArg Sigma.fst (h1 ⟨s.1, hs⟩)) LinearMap.id)
              else
                let s₂ : Fin l₂.length := ⟨s.1 - l₁.length,
                  by have hs2 := s.2; simp only [List.length_append] at hs2; omega⟩
                have he_s : (l₁ ++ l₂)[s.1]'s.2 = l₂[s₂.1]'s₂.2 := by
                  simpa [s₂, show l₁.length + (s.1 - l₁.length) = s.1 by omega] using h2 s₂
                (f₂ s₂).comp (castHom rfl (congrArg Sigma.fst he_s) LinearMap.id)
          refine ⟨fn12, fun x => ?_⟩
          rw [← hf₁ x, ← hf₂ x, ← Equiv.sum_comp (finCongr List.length_append.symm),
            Fin.sum_univ_add]; congr 1
          · exact Finset.sum_congr rfl fun s _ => by
              let t : Fin (l₁ ++ l₂).length :=
                (finCongr List.length_append.symm) (Fin.castAdd l₂.length s)
              have hts : t.1 < l₁.length := s.2
              change fn12 t (((l₁ ++ l₂)[t.1]'t.2).2 x) = f₁ s ((l₁[s.1]'s.2).2 x)
              dsimp only [fn12]; rw [dif_pos hts]
              exact hvp _ _ (h1 s) (f₁ s) x
          · exact Finset.sum_congr rfl fun s _ => by
              let t : Fin (l₁ ++ l₂).length :=
                (finCongr List.length_append.symm) (Fin.natAdd l₁.length s)
              have htv : t.1 = l₁.length + s.1 := rfl
              have hns : ¬ t.1 < l₁.length := by rw [htv]; omega
              have hts2 : (⟨t.1 - l₁.length, by
                  have hs2 := t.2; simp only [List.length_append] at hs2; omega⟩ :
                  Fin l₂.length) = s :=
                Fin.ext (by dsimp only; rw [htv]; omega)
              have he_t : (l₁ ++ l₂)[t.1]'t.2 = l₂[s.1]'s.2 := h2 s
              change fn12 t (((l₁ ++ l₂)[t.1]'t.2).2 x) = f₂ s ((l₂[s.1]'s.2).2 x)
              dsimp only [fn12]; rw [dif_neg hns]; simp only [LinearMap.comp_apply]
              refine Eq.trans ?_ (hvp _ _ he_t (f₂ s) x)
              exact (show ∀ (s' : Fin l₂.length) (_ : s' = s)
                  (he' : (l₁ ++ l₂)[t.1]'t.2 = l₂[s'.1]'s'.2),
                  f₂ s' (castHom rfl (congrArg Sigma.fst he') LinearMap.id
                    (((l₁ ++ l₂)[t.1]'t.2).2 x)) =
                  f₂ s (castHom rfl (congrArg Sigma.fst he_t) LinearMap.id
                    (((l₁ ++ l₂)[t.1]'t.2).2 x)) from by
                rintro _ rfl _; rfl) _ hts2 (hts2.symm ▸ he_t)
        let vR : obj (Sum.inr (i, l)) → Y :=
          fun x => if hR : l.1 + 1 < h then αR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0
        let vL : obj (Sum.inr (i, l)) → Y :=
          fun x => if hL : 0 < l.1 then αL hL (fL i l hL x) else 0
        let vP : obj (Sum.inr (i, l)) → Y :=
          fun x => match hp : pMid (i, l) with
            | none => 0 | some j => αP j hp (fP (i, l) j hp x)
        rcases happ (lR ++ lL) lP (fun x => vR x + vL x) vP (happ lR lL vR vL
          (by by_cases hR : l.1 + 1 < h
              · have hl1 : lR.length = 1 := by simp [lR, hR]
                have he0 : ∀ s : Fin lR.length, lR[s.1]'s.2 =
                    ⟨Sum.inr (i, ⟨l.1 + 1, hR⟩), fR i l ⟨l.1 + 1, hR⟩ rfl⟩ := fun s => by
                  have hs0 : s.1 = 0 := by have := s.2; omega
                  simp [hs0, lR, hR]
                exact ⟨fun s => (αR hR).comp
                    (castHom rfl (congrArg Sigma.fst (he0 s)) LinearMap.id),
                  fun x => by
                    dsimp only [vR]
                    rw [dif_pos hR, ← Equiv.sum_comp (finCongr hl1.symm), Fin.sum_univ_one]
                    exact (show ∀ (p q : Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) (hpq : p = q)
                        (fq : obj q.1 →ₗ[Alg] Y),
                        fq (castHom rfl (congrArg Sigma.fst hpq) LinearMap.id (p.2 x)) = fq (q.2 x)
                      from by rintro _ _ rfl _; rfl) _ _ (he0 _) (αR hR)⟩
              · have hl0 : lR.length = 0 := by simp [lR, hR]
                exact ⟨fun s => Fin.elim0 (hl0 ▸ s), fun _ => by
                  dsimp only [vR]; rw [dif_neg hR, ← Equiv.sum_comp (finCongr hl0.symm)]; rfl⟩)
          (by by_cases hL : 0 < l.1
              · let uL : Fin e ⊕ (Fin e × Fin h) :=
                  Sum.inr (sh i, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)
                have hl1 : lL.length = 1 := by simp [lL, hL]
                have he0 : ∀ s : Fin lL.length, lL[s.1]'s.2 = ⟨uL, fL i l hL⟩ := fun s => by
                  have hs0 : s.1 = 0 := by have := s.2; omega
                  simp [hs0, lL, hL, uL]
                exact ⟨fun s => (αL hL).comp
                    (castHom rfl (congrArg Sigma.fst (he0 s)) LinearMap.id),
                  fun x => by
                    dsimp only [vL]
                    rw [dif_pos hL, ← Equiv.sum_comp (finCongr hl1.symm), Fin.sum_univ_one]
                    exact (show ∀ (p q : Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) (hpq : p = q)
                        (fq : obj q.1 →ₗ[Alg] Y),
                        fq (castHom rfl (congrArg Sigma.fst hpq) LinearMap.id (p.2 x)) = fq (q.2 x)
                      from by rintro _ _ rfl _; rfl) _ _ (he0 _) (αL hL)⟩
              · have hl0 : lL.length = 0 := by simp [lL, hL]
                exact ⟨fun s => Fin.elim0 (hl0 ▸ s), fun _ => by
                  dsimp only [vL]; rw [dif_neg hL, ← Equiv.sum_comp (finCongr hl0.symm)]; rfl⟩))
          (by have hpo : ∃ o, pMid (i, l) = o := ⟨pMid (i, l), rfl⟩
              rcases hpo with ⟨_ | j, hp⟩
              · have hl0 : lP.length = 0 := by
                  dsimp only [lP]; split
                  · rfl
                  · next _ h0 => exact nomatch hp.symm.trans h0
                exact ⟨fun s => Fin.elim0 (hl0 ▸ s), fun x => by
                  rw [← Equiv.sum_comp (finCongr hl0.symm)]; dsimp only [vP]
                  split
                  · rfl
                  · next _ h0 => exact nomatch hp.symm.trans h0⟩
              · have hlP_eq : lP = [⟨Sum.inl j, fP (i, l) j hp⟩] := by
                  dsimp only [lP]; split
                  · next h0 => exact nomatch hp.symm.trans h0
                  · next _ h0 => cases Option.some.inj (hp.symm.trans h0); rfl
                have hl1 : lP.length = 1 := by rw [hlP_eq]; rfl
                have he0 : ∀ s : Fin lP.length,
                    lP[s.1]'s.2 = ⟨Sum.inl j, fP (i, l) j hp⟩ := fun s => by
                  have hs0 : s.1 = 0 := by have := s.2; omega
                  simp only [hlP_eq, hs0]; rfl
                exact ⟨fun s => (αP j hp).comp
                    (castHom rfl (congrArg Sigma.fst (he0 s)) LinearMap.id),
                  fun x => by
                    rw [← Equiv.sum_comp (finCongr hl1.symm), Fin.sum_univ_one]
                    refine ((show ∀ (p q : Σ y, obj (Sum.inr (i, l)) →ₗ[Alg] obj y) (hpq : p = q)
                        (fq : obj q.1 →ₗ[Alg] Y),
                        fq (castHom rfl (congrArg Sigma.fst hpq) LinearMap.id (p.2 x)) = fq (q.2 x)
                      from by rintro _ _ rfl _; rfl) _ _ (he0 _) (αP j hp)).trans ?_
                    dsimp only [vP]; split
                    · next h0 => exact nomatch hp.symm.trans h0
                    · next _ h0 => cases Option.some.inj (hp.symm.trans h0); rfl⟩)
          with ⟨fn, hfn⟩
        refine ⟨fun s => (fn s).comp (castHom rfl (eqI.apply_symm_apply _) LinearMap.id),
          fun x => ?_⟩
        refine (Finset.sum_congr rfl fun s _ =>
          hcc hx.symm (eqI.apply_symm_apply _) (fn s) (ops[s.1]'s.2).2 x).trans ?_
        exact (hfn _).trans ((hα _).trans (hg' x)))
    M with ⟨N, ts, ⟨eqM⟩⟩
  exact ⟨N, fun a => eqI (ts a), ⟨eqM⟩⟩

private lemma btCartan_det_of_meshRel (T : BrauerTree)
    (cfn : Fin T.numEdges ⊕ (Fin T.numEdges × Fin (T.mult * T.numEdges)) →
      Fin T.numEdges ⊕ (Fin T.numEdges × Fin (T.mult * T.numEdges)) → ℤ)
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hP_hom :
      let _ := T.instFintype; let _ := T.instDecidableEq
      ∀ i j : Fin T.numEdges, cfn (Sum.inl i) (Sum.inl j) =
        ∑ v : T.V, if v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1
          then (T.vertexMult v : ℤ) else 0)
    (hmesh_rel : ∀ x (u : Fin T.numEdges × Fin (T.mult * T.numEdges)),
      (∑ j : Fin T.numEdges, cfn x (Sum.inl j) *
        (if pMid ((⟨(u.1.1 + T.numEdges - 1) % T.numEdges,
            Nat.mod_lt _ (btValency_spec T).1⟩ : Fin T.numEdges), u.2) = some j then -1 else 0)) +
      (∑ w : Fin T.numEdges × Fin (T.mult * T.numEdges),
        cfn x (Sum.inr w) * stableMeshMatrix T.numEdges (T.mult * T.numEdges) u w) =
      if x = Sum.inr u then 1 else 0) :
    (Matrix.of cfn).det = 1 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let e := T.numEdges; let h := T.mult * e; have he : 0 < e := (btValency_spec T).1
  let pCol : Matrix (Fin e) (Fin e × Fin h) ℤ := fun j u =>
    if pMid (⟨(u.1.1 + e - 1) % e, Nat.mod_lt _ he⟩, u.2) = some j then -1 else 0
  let C := Matrix.of cfn
  let CB : Matrix (Fin e) (Fin e) ℤ := Matrix.of fun i j => cfn (Sum.inl i) (Sum.inl j)
  have hmul : C * Matrix.fromBlocks 1 pCol 0 (stableMeshMatrix e h).transpose =
      Matrix.fromBlocks CB 0 (Matrix.of fun u j => cfn (Sum.inr u) (Sum.inl j)) 1 := by
    ext (i | u) (j | v)
    · simp [C, CB, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · have h0 := hmesh_rel (Sum.inl i) v
      rw [if_neg (by simp)] at h0
      exact (by simp only [C, pCol, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]; exact h0)
    · simp [C, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · have h0 := hmesh_rel (Sum.inr u) v
      dsimp only [C, pCol, Matrix.of_apply, Matrix.mul_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
      rw [Fintype.sum_sum_type, Matrix.one_apply]
      exact h0.trans (by by_cases huv : u = v <;> simp [huv])
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one, Matrix.det_transpose,
    stableMeshMatrix_det_brauer he T.mult_pos,
    show CB = (Matrix.of fun e₁ e₂ : T.Edge =>
      ∑ v : T.V, if v ∈ e₁.1 ∧ v ∈ e₂.1 then (T.vertexMult v : ℤ) else 0).submatrix
      (btEdgeEquiv T) (btEdgeEquiv T) by ext i j; dsimp [CB]; exact hP_hom i j,
    Matrix.det_submatrix_equiv_self, btCartan_det T] at hdet
  have hpos : ((T.mult : ℤ) * e + 1) ≠ 0 := by
    have := Int.mul_pos (Int.natCast_pos.mpr T.mult_pos) (Int.natCast_pos.mpr he); omega
  exact mul_right_cancel₀ hpos (hdet.trans (one_mul _).symm)

private lemma plift_finrank (K : Type u) [Field K] {P : Prop} [Decidable P] {M : P → Type u}
    [∀ h, AddCommGroup (M h)] [∀ h, Module K (M h)] :
    Module.finrank K (∀ h : PLift P, M h.1) =
      if h : P then Module.finrank K (M h) else 0 := by
  by_cases h : P
  · rw [dif_pos h]
    exact LinearEquiv.finrank_eq (R := K)
      { toFun := fun f => f ⟨h⟩, invFun := fun v _ => v,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · have : Subsingleton (∀ h : PLift P, M h.1) := ⟨fun _ _ => funext fun h' => absurd h'.1 h⟩
    rw [dif_neg h]; exact Module.finrank_zero_of_subsingleton

private lemma btIso_of_retract {Alg X Y : Type u} [Ring Alg]
    [AddCommGroup X] [Module Alg X] [AddCommGroup Y] [Module Alg Y]
    (hX : IsLocalRing (Module.End Alg X)) (hY : IsLocalRing (Module.End Alg Y))
    (f : X →ₗ[Alg] Y) (g : Y →ₗ[Alg] X) (hgf : g.comp f = LinearMap.id) :
    Nonempty (X ≃ₗ[Alg] Y) := by
  let _ := hY
  let p : Module.End Alg Y := f.comp g
  have hp : p * (1 - p) = 0 := by
    rw [mul_sub, mul_one]; ext y
    change f (g y) - f ((g.comp f) (g y)) = 0
    rw [hgf]; exact sub_self (f (g y))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show p + (1 - p) = 1 by abel) with
    ⟨u, hu⟩ | ⟨u, hu⟩
  · have hfg : f.comp g = LinearMap.id := by
      have h1p : (1 : Module.End Alg Y) - p = 0 := by
        have := congrArg (u.inv * ·) hp
        rw [mul_zero, ← mul_assoc, ← hu, u.inv_val, one_mul, hu] at this; exact this
      exact (sub_eq_zero.mp h1p).symm
    exact ⟨LinearEquiv.ofLinearMap f g hfg hgf⟩
  · exfalso; have hp0 : p = 0 := by
      have := congrArg (· * u.inv) hp
      simpa only [mul_assoc, ← hu, u.val_inv, mul_one, zero_mul] using this
    have h10 : (1 : Module.End Alg X) = 0 := LinearMap.ext fun x => by
      have h0 := congrArg g (LinearMap.congr_fun hp0 (f x))
      change (g.comp f) ((g.comp f) x) = g 0 at h0
      rw [hgf, map_zero] at h0; exact h0
    let _ := hX; exact one_ne_zero h10

private lemma btHeller_almostSplit (K : Type u) [Field K] (T : BrauerTree)
    (i : Fin T.numEdges) (l : Fin (T.mult * T.numEdges))
    {U V Mid : Type u} [AddCommGroup U] [Module K U] [Module (BrauerTreeAlgebra K T) U]
    [IsScalarTower K (BrauerTreeAlgebra K T) U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [Module (BrauerTreeAlgebra K T) V]
    [IsScalarTower K (BrauerTreeAlgebra K T) V] [FiniteDimensional K V]
    [AddCommGroup Mid] [Module K Mid] [Module (BrauerTreeAlgebra K T) Mid]
    [IsScalarTower K (BrauerTreeAlgebra K T) Mid] [FiniteDimensional K Mid]
    (eU0 : let _ := btTubeMA K T
      U ≃ₗ[BrauerTreeAlgebra K T] btTubeObj K T (Sum.inr (i, l)))
    (eV0 : let _ := btTubeMA K T
      V ≃ₗ[BrauerTreeAlgebra K T] btTubeObj K T
        (Sum.inr (⟨(i.1 + 1) % T.numEdges, Nat.mod_lt _ (btValency_spec T).1⟩, l)))
    (hVloc : IsLocalRing (Module.End (BrauerTreeAlgebra K T) V))
    (ιM : U →ₗ[BrauerTreeAlgebra K T] Mid) (πM : Mid →ₗ[BrauerTreeAlgebra K T] V)
    (hιM_inj : Function.Injective ιM) (hπM_surj : Function.Surjective πM)
    (hker_πM : LinearMap.ker πM = LinearMap.range ιM)
    (hnonsplit : ¬ ∃ s : V →ₗ[BrauerTreeAlgebra K T] Mid, πM.comp s = LinearMap.id)
    (hrad_M : ∀ ψ : Module.End (BrauerTreeAlgebra K T) U, ¬ IsUnit ψ →
      ∃ f : Mid →ₗ[BrauerTreeAlgebra K T] U, f.comp ιM = ψ) :
    (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module (BrauerTreeAlgebra K T) Y]
        [IsScalarTower K (BrauerTreeAlgebra K T) Y] [FiniteDimensional K Y]
        (g : U →ₗ[BrauerTreeAlgebra K T] Y),
        (¬ ∃ r : Y →ₗ[BrauerTreeAlgebra K T] U, r.comp g = LinearMap.id) →
        ∃ f : Mid →ₗ[BrauerTreeAlgebra K T] Y, f.comp ιM = g) ∧
    (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module (BrauerTreeAlgebra K T) Y]
        [IsScalarTower K (BrauerTreeAlgebra K T) Y] [FiniteDimensional K Y]
        (g : Y →ₗ[BrauerTreeAlgebra K T] V),
        (¬ ∃ s : V →ₗ[BrauerTreeAlgebra K T] Y, g.comp s = LinearMap.id) →
        ∃ f : Y →ₗ[BrauerTreeAlgebra K T] Mid, πM.comp f = g) := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  let _ := btTubeAG K T; let _ := btTubeMK K T
  let _ := btTubeMA K T; let _ := btTubeTw K T; let _ := btTubeFD K T
  let e := T.numEdges; let h := T.mult * T.numEdges
  have he : 0 < e := (btValency_spec T).1
  let sh : Fin e → Fin e := fun a => ⟨(a.1 + 1) % e, Nat.mod_lt _ he⟩
  have hw_val := (btW_spec T).2.1
  rcases btTrace_spec K T with ⟨htr_sym, htr_nd⟩
  have hidem := (btRel_basic K T).1
  rcases btOmega_cover K T (btW T (sh i) l) (hw_val (sh i) l) with
    ⟨hΩ1, k₁, j₁, ι₁, π₁, hι₁_inj, hπ₁_surj, hker₁⟩
  rcases btOmega_cover K T (btOmega T (btW T (sh i) l)) hΩ1 with
    ⟨hΩ2, k₀, j₀s, ι₀, π₀, hι₀_inj, hπ₀_surj, hker₀⟩
  have hΩ2_eq : btOmega T (btOmega T (btW T (sh i) l)) = btW T i l := by
    rw [btOmega_btW T (sh i) l, btOmega_btW T]; congr 1
    · apply Fin.ext; dsimp only [sh]
      have hll : l.1 < h := l.2
      have h1 : (((i.1 + 1) % e + l.1) % e + (T.mult * T.numEdges - 1 - l.1)) % e =
          (i.1 + T.mult * e) % e := by
        rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod]
        exact congrArg (· % e) (by change _ = i.1 + h; omega)
      exact h1.trans (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])
    · exact Fin.ext (by dsimp; omega)
  let _ := btStrModInst K T _ hΩ1; let _ := btStrModInst K T _ hΩ2
  let _ := btStrModInst K T _ (hw_val (sh i) l)
  let _ := btStrMod_tower K T _ (hw_val (sh i) l)
  let eU : btTubeObj K T (Sum.inr (i, l)) ≃ₗ[Alg]
      btStrSpace K (btOmega T (btOmega T (btW T (sh i) l))) :=
    (show ∀ {s₁ s₂ : BTStr T} (h₁ : btValid T s₁) (h₂ : btValid T s₂), s₁ = s₂ →
        (let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
         btStrSpace K s₁ ≃ₗ[Alg] btStrSpace K s₂) from
      fun {_ _} h₁ _ heq => heq ▸ (let _ := btStrModInst K T _ h₁; LinearEquiv.refl Alg _))
      (hw_val i l) hΩ2 hΩ2_eq.symm
  let eU' : U ≃ₗ[Alg] btStrSpace K (btOmega T (btOmega T (btW T (sh i) l))) := eU0.trans eU
  let j₀_m : U →ₗ[Alg] ∀ a : Fin k₀, btProj K T (j₀s a) := ι₀.comp eU'.toLinearMap
  let q_m : (∀ a : Fin k₀, btProj K T (j₀s a)) →ₗ[Alg] ∀ c : Fin k₁, btProj K T (j₁ c) :=
    ι₁.comp π₀
  let p_m : (∀ c : Fin k₁, btProj K T (j₁ c)) →ₗ[Alg] V := eV0.symm.toLinearMap.comp π₁
  have hker_q : LinearMap.ker q_m = LinearMap.range j₀_m := by
    ext w; simp only [q_m, j₀_m, LinearMap.mem_ker, LinearMap.comp_apply,
      show ι₁ (π₀ w) = 0 ↔ π₀ w = 0 from
        ⟨fun h => hι₁_inj (h.trans (map_zero ι₁).symm), fun h => h ▸ map_zero ι₁⟩]
    change w ∈ LinearMap.ker π₀ ↔ _; rw [hker₀]
    exact ⟨fun ⟨z, hz⟩ => ⟨eU'.symm z, by simp [hz]⟩, fun ⟨x, hx⟩ => ⟨eU' x, hx⟩⟩
  have hker_p : LinearMap.ker p_m = LinearMap.range q_m := by
    ext w; change eV0.symm (π₁ w) = 0 ↔ _
    rw [show eV0.symm (π₁ w) = 0 ↔ π₁ w = 0 from
      ⟨fun h => eV0.symm.injective (h.trans (map_zero _).symm), fun h => h ▸ map_zero _⟩]
    change w ∈ LinearMap.ker π₁ ↔ _; rw [hker₁]
    exact ⟨fun ⟨z, hz⟩ => by rcases hπ₀_surj z with ⟨v, rfl⟩; exact ⟨v, hz⟩,
      fun ⟨v, hv⟩ => ⟨π₀ v, hv⟩⟩
  exact symmetric_heller_almostSplit (btTrace K T) htr_sym htr_nd
    (fun a => btE K T (j₀s a)) (fun a => hidem (j₀s a))
    (fun c => btE K T (j₁ c)) (fun c => hidem (j₁ c))
    hVloc j₀_m q_m p_m (eV0.symm.surjective.comp hπ₁_surj) hker_p
    (hι₀_inj.comp eU'.injective) hker_q
    ιM πM hιM_inj hπM_surj hker_πM hnonsplit hrad_M

private lemma btMesh_AR_radFac (K : Type u) [Field K] (T : BrauerTree)
    (i : Fin T.numEdges) (l : Fin (T.mult * T.numEdges))
    (TP : Type u) [AddCommGroup TP] [Module (BrauerTreeAlgebra K T) TP]
    (fP0 : let _ := btTubeAG K T; let _ := btTubeMA K T
      btTubeObj K T (Sum.inr (i, l)) →ₗ[BrauerTreeAlgebra K T] TP) :
    let Alg := BrauerTreeAlgebra K T
    let e := T.numEdges; let h := T.mult * T.numEdges
    let he : 0 < e := (btValency_spec T).1
    let sh : Fin e → Fin e := fun j => ⟨(j.1 + 1) % e, Nat.mod_lt _ he⟩
    let lSub : Fin h := ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩
    let obj := btTubeObj K T
    let _ := btTubeAG K T; let _ := btTubeMA K T
    let TR := ∀ hR : PLift (l.1 + 1 < h), obj (Sum.inr (i, ⟨l.1 + 1, hR.1⟩))
    let TL := ∀ _ : PLift (0 < l.1), obj (Sum.inr (sh i, lSub))
    ∀ (ιM : obj (Sum.inr (i, l)) →ₗ[Alg] TR × TL × TP),
      (∀ x, ιM x = (fun hR => btTubeFR K T i l ⟨l.1 + 1, hR.1⟩ rfl x,
        fun hL => btTubeFL K T i l hL.1 x, fP0 x)) →
      ∀ ψ : Module.End Alg (obj (Sum.inr (i, l))), ¬ IsUnit ψ →
        ∃ f : (TR × TL × TP) →ₗ[Alg] obj (Sum.inr (i, l)), f.comp ιM = ψ := by
  let _ := btTubeAG K T; let _ := btTubeMK K T; let _ := btTubeMA K T
  intro Alg e h he sh lSub obj _ _ TR TL ιM hιM ψ hnu
  have hw := btW_spec T
  have hw_val := hw.2.1; have hw_ru := hw.2.2.1; have hw_top := hw.2.2.2.1
  have hw_m0 := hw.2.2.2.2.1; have hw_ld := hw.2.2.2.2.2.1
  let _ : ∀ j m, Module Alg (btStrSpace K (btW T j m)) :=
    fun j m => btStrModInst K T _ (hw_val j m)
  rcases btStr_rad_fac K T (btW T i l) (hw_val i l) ψ hnu with ⟨αR, αL, hα⟩
  exact ⟨{
    toFun := fun m =>
      (if hR : l.1 + 1 < h then αR _ (hw_val i ⟨l.1 + 1, hR⟩) (hw_ru i l hR) (m.1 ⟨hR⟩)
       else 0) +
      (if hL : 0 < l.1 then αL _ (hw_val (sh i) lSub) (hw_ld i l hL) (m.2.1 ⟨hL⟩) else 0)
    map_add' := fun a b => by
      dsimp only
      rw [show ∀ (r1 r2 l1 l2 : obj (Sum.inr (i, l))),
          (r1 + l1) + (r2 + l2) = (r1 + r2) + (l1 + l2) by intros; abel]
      congr 1
      · by_cases hR : l.1 + 1 < h
        · rw [dif_pos hR, dif_pos hR, dif_pos hR]; exact map_add _ (a.1 ⟨hR⟩) (b.1 ⟨hR⟩)
        · rw [dif_neg hR, dif_neg hR, dif_neg hR, add_zero]
      · by_cases hL : 0 < l.1
        · rw [dif_pos hL, dif_pos hL, dif_pos hL]; exact map_add _ (a.2.1 ⟨hL⟩) (b.2.1 ⟨hL⟩)
        · rw [dif_neg hL, dif_neg hL, dif_neg hL, add_zero]
    map_smul' := fun r a => by
      dsimp only [RingHom.id_apply]; rw [smul_add]; congr 1
      · by_cases hR : l.1 + 1 < h
        · rw [dif_pos hR, dif_pos hR]; exact map_smul _ r (a.1 ⟨hR⟩)
        · rw [dif_neg hR, dif_neg hR, smul_zero]
      · by_cases hL : 0 < l.1
        · rw [dif_pos hL, dif_pos hL]; exact map_smul _ r (a.2.1 ⟨hL⟩)
        · rw [dif_neg hL, dif_neg hL, smul_zero] },
    LinearMap.ext fun x => by
      have hll : l.1 < T.mult * T.numEdges := l.2
      rw [← hα x]; dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk]; rw [hιM x]; dsimp only [btTubeFR, btTubeFL]; congr 1
      · by_cases hR : l.1 + 1 < h
        · rw [dif_pos hR]; split
          · next h0 => exact nomatch (hw_ru i l hR).symm.trans h0
          · next sR h0 =>
            cases Option.some.inj ((hw_ru i l hR).symm.trans h0); rfl
        · rw [dif_neg hR]; split
          · rfl
          · next sR h0 =>
            exact nomatch ((hw_top i l (by change l.1 + 1 = h; omega)).1).symm.trans h0
      · by_cases hL : 0 < l.1
        · rw [dif_pos hL]; split
          · next h0 => exact nomatch (hw_ld i l hL).symm.trans h0
          · next sL h0 =>
            have he : btW T (sh i) lSub = sL :=
              Option.some.inj ((hw_ld i l hL).symm.trans h0)
            rw [dif_pos (he ▸ hw_val (sh i) lSub)]
            exact (show ∀ (s₁ s₂ : BTStr T) (_ : s₁ = s₂) (v₁ : btValid T s₁)
                (v₂ : btValid T s₂) (p₁ : btLeftDown T (btW T i l) = some s₁)
                (p₂ : btLeftDown T (btW T i l) = some s₂),
                αL s₁ v₁ p₁ (btFL K T (hw_val i l) v₁ p₁ x) =
                  αL s₂ v₂ p₂ (btFL K T (hw_val i l) v₂ p₂ x) from by
              rintro _ _ rfl _ _ _ _; rfl) _ _ he _ _ _ _
        · rw [dif_neg hL]; split
          · rfl
          · next sL h0 => exact nomatch ((hw_m0 i l (by omega)).2).symm.trans h0⟩

private lemma btMesh_AR (K : Type u) [Field K] (T : BrauerTree)
    (hobj_loc :
      let _ := btTubeAG K T; let _ := btTubeMK K T
      let _ := btTubeMA K T; let _ := btTubeTw K T
      ∀ x, IsSplitLocalAlg K (Module.End (BrauerTreeAlgebra K T) (btTubeObj K T x)))
    (hobj_ni :
      let _ := btTubeAG K T; let _ := btTubeMA K T
      ∀ x y, Nonempty (btTubeObj K T x ≃ₗ[BrauerTreeAlgebra K T] btTubeObj K T y) → x = y)
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hpMid_iff : ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j))
    (hRad_v : ∀ j, btValid T (btRadP T (btD0s T j)))
    (hTop_v : ∀ j, btValid T (btTopP T (btD0s T j)))
    (fPj : ∀ j, let _ := btStrModInst K T _ (hRad_v j)
      btStrSpace K (btRadP T (btD0s T j)) →ₗ[BrauerTreeAlgebra K T] btProj K T j)
    (gPj : ∀ j, let _ := btStrModInst K T _ (hTop_v j)
      btProj K T j →ₗ[BrauerTreeAlgebra K T] btStrSpace K (btTopP T (btD0s T j)))
    (hfPj_inj : ∀ j, let _ := btStrModInst K T _ (hRad_v j); Function.Injective (fPj j))
    (hgfPj : ∀ j (v : btStrSpace K (btRadP T (btD0s T j)))
      (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      let _ := btStrModInst K T _ (hRad_v j); let _ := btStrModInst K T _ (hTop_v j)
      let d := btD0s T j; let v₀ := T.valency d.fst; let v₁ := T.valency d.snd
      gPj j (fPj j v) q =
        if h0 : v₁ ≤ q.1 then v ⟨q.1 - v₁, by
          have hq2 := q.2; simp only [btRadP, btTopP, List.length_append,
            List.length_replicate] at hq2 ⊢
          have := ((btValency_spec T).2.1 d.fst).2.2
          have := ((btValency_spec T).2.1 d.snd).2.2; dsimp [v₀, v₁] at *; omega⟩
        else if h1 : q.1 + 1 < v₁ then v ⟨v₀ + q.1, by
          have hv0p := ((btValency_spec T).2.1 d.fst).2.2
          have hv1p := ((btValency_spec T).2.1 d.snd).2.2
          change v₀ + q.1 < (List.replicate (v₀ - 1) false ++
            List.replicate (v₁ - 1) true).length + 1
          rw [List.length_append, List.length_replicate, List.length_replicate]; omega⟩
        else 0)
    (hgPj_surj : ∀ j (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      let _ := btStrModInst K T _ (hTop_v j)
      ∃ y : btProj K T j, gPj j y = Pi.single q 1) :
    let Alg := BrauerTreeAlgebra K T
    let e := T.numEdges; let h := T.mult * T.numEdges
    let he : 0 < e := (btValency_spec T).1
    let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
    let hw := btW_spec T
    let obj := btTubeObj K T
    let _ := btTubeAG K T; let _ := btTubeMA K T
    let _ : ∀ i l, Module Alg (btStrSpace K (btW T i l)) :=
      fun i l => btStrModInst K T _ (hw.2.1 i l)
    let fR := btTubeFR K T
    let fL := btTubeFL K T
    let fP := btTubeFP K T pMid hpMid_iff hRad_v fPj
    let gP := btTubeGP K T pMid hpMid_iff hTop_v gPj
    let meshNeg (u : Fin e × Fin h) : Bool := !(pMid u).isSome
    ∀ (i : Fin e) (l : Fin h),
      (∀ (yR : ∀ hl : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)))
        (yL : ∀ _ : 0 < l.1, obj (Sum.inr (sh i,
              ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
        (yP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j)),
        (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR) else 0) +
        (if hL : 0 < l.1 then
          let w := fR (sh i)
              ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
              (Nat.sub_add_cancel hL).symm (yL hL)
          if meshNeg (i, l) then -w else w else 0) -
        (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (yP j hp)) = 0 →
        ∃ x : obj (Sum.inr (i, l)),
          (∀ hR, fR i l ⟨l.1 + 1, hR⟩ rfl x = yR hR) ∧
          (∀ hL, fL i l hL x = yL hL) ∧
          (∀ j hp, fP (i, l) j hp x = yP j hp)) ∧
      (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module Alg Y] [IsScalarTower K Alg Y]
          [FiniteDimensional K Y] (g : obj (Sum.inr (i, l)) →ₗ[Alg] Y),
        (¬ ∃ ret : Y →ₗ[Alg] obj (Sum.inr (i, l)), ret.comp g = LinearMap.id) →
        ∃ (αR : ∀ hR : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)) →ₗ[Alg] Y)
          (αL : ∀ _ : 0 < l.1, obj (Sum.inr (sh i,
                ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)) →ₗ[Alg] Y)
          (αP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j) →ₗ[Alg] Y),
          ∀ x,
            (if hR : l.1 + 1 < h then αR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
            (if hL : 0 < l.1 then αL hL (fL i l hL x) else 0) +
            (match hp : pMid (i, l) with
              | none => 0 | some j => αP j hp (fP (i, l) j hp x)) = g x) ∧
      (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module Alg Y] [IsScalarTower K Alg Y]
          [FiniteDimensional K Y] (g : Y →ₗ[Alg] obj (Sum.inr (sh i, l))),
        (¬ ∃ sec : obj (Sum.inr (sh i, l)) →ₗ[Alg] Y, g.comp sec = LinearMap.id) →
        ∃ (βR : ∀ hR : l.1 + 1 < h, Y →ₗ[Alg] obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))
          (βL : ∀ _ : 0 < l.1, Y →ₗ[Alg] obj (Sum.inr (sh i,
                ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
          (βP : ∀ j, pMid (i, l) = some j → Y →ₗ[Alg] obj (Sum.inl j)),
          ∀ z,
            (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (βR hR z) else 0) +
            (if hL : 0 < l.1 then
              let w := fR (sh i)
                  ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
                  (Nat.sub_add_cancel hL).symm (βL hL z)
              if meshNeg (i, l) then -w else w else 0) -
            (match hp : pMid (i, l) with
              | none => 0 | some j => gP (i, l) j hp (βP j hp z)) = g z) ∧
      (∀ (yR : ∀ hR : l.1 + 1 < h,
            obj (Sum.inr (sh i, l)) →ₗ[Alg] obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))
          (yL : ∀ _ : 0 < l.1, obj (Sum.inr (sh i, l)) →ₗ[Alg]
            obj (Sum.inr (sh i, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)))
          (yP : ∀ j, pMid (i, l) = some j → obj (Sum.inr (sh i, l)) →ₗ[Alg] obj (Sum.inl j)),
        ¬ ∀ z,
          (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR z) else 0) +
          (if hL : 0 < l.1 then
            let w := fR (sh i)
                ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩ l
                (Nat.sub_add_cancel hL).symm (yL hL z)
            if meshNeg (i, l) then -w else w else 0) -
          (match hp : pMid (i, l) with
            | none => 0 | some j => gP (i, l) j hp (yP j hp z)) = z) := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let instAG := btTubeAG K T; let instMK := btTubeMK K T
  let instMA := btTubeMA K T; let instTw := btTubeTw K T; let instFD := btTubeFD K T
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  intro Alg e h he sh hw obj _ _ _ fR fL fP gP meshNeg
  have hw_val := hw.2.1
  have hmesh_all := btMesh_all K T pMid hpMid_iff hRad_v hTop_v fPj gPj hfPj_inj hgfPj hgPj_surj
  have hiso_of_ret : ∀ {X Y : Type u} [AddCommGroup X] [Module Alg X]
      [AddCommGroup Y] [Module Alg Y],
      IsLocalRing (Module.End Alg X) → IsLocalRing (Module.End Alg Y) →
      ∀ (f : X →ₗ[Alg] Y) (g : Y →ₗ[Alg] X), g.comp f = LinearMap.id → Nonempty (X ≃ₗ[Alg] Y) :=
    fun hX hY f g hgf => btIso_of_retract hX hY f g hgf
  intro i l
  rcases hmesh_all i l with ⟨hinj, hsurj, hcomp, hdim⟩
  let TR := ∀ hR : PLift (l.1 + 1 < h), obj (Sum.inr (i, ⟨l.1 + 1, hR.1⟩))
  let lSub : Fin h := ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩
  let TL := ∀ _ : PLift (0 < l.1), obj (Sum.inr (sh i, lSub))
  let TP := ∀ j : Fin e, ∀ _ : PLift (pMid (i, l) = some j), obj (Sum.inl j)
  let _ := instAG (Sum.inr (sh i, lSub))
  let _ := instMK (Sum.inr (sh i, lSub))
  let _ := instMA (Sum.inr (sh i, lSub))
  let _ := instTw (Sum.inr (sh i, lSub))
  let _ := instFD (Sum.inr (sh i, lSub))
  let Mid := TR × TL × TP
  let ιM : obj (Sum.inr (i, l)) →ₗ[Alg] Mid :=
    { toFun := fun x => (fun hR => fR i l ⟨l.1 + 1, hR.1⟩ rfl x, fun hL => fL i l hL.1 x,
        fun j hp => fP (i, l) j hp.1 x)
      map_add' := fun a b => Prod.ext (funext fun _ => map_add _ a b)
        (Prod.ext (funext fun _ => map_add _ a b)
          (funext fun _ => funext fun _ => map_add _ a b))
      map_smul' := fun r a => Prod.ext (funext fun _ => map_smul _ r a)
        (Prod.ext (funext fun _ => map_smul _ r a)
          (funext fun _ => funext fun _ => map_smul _ r a)) }
  let πM : Mid →ₗ[Alg] obj (Sum.inr (sh i, l)) :=
    { toFun := fun m =>
        (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (m.1 ⟨hR⟩) else 0) +
        (if hL : 0 < l.1 then
          let w := fR (sh i) lSub l (Nat.sub_add_cancel hL).symm (m.2.1 ⟨hL⟩)
          if meshNeg (i, l) then -w else w else 0) -
        (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (m.2.2 j ⟨hp⟩))
      map_add' := fun a b => by
        dsimp only
        suffices ∀ (r1 r2 l1 l2 p1 p2 : obj (Sum.inr (sh i, l))),
            (r1 + r2) + (l1 + l2) - (p1 + p2) = (r1 + l1 - p1) + (r2 + l2 - p2) by
          refine Eq.trans ?_ (this _ _ _ _ _ _); congr 1
          · congr 1
            · by_cases hR : l.1 + 1 < h
              · rw [dif_pos hR, dif_pos hR, dif_pos hR]; exact map_add _ (a.1 ⟨hR⟩) (b.1 ⟨hR⟩)
              · rw [dif_neg hR, dif_neg hR, dif_neg hR, add_zero]
            · by_cases hL : 0 < l.1
              · rw [dif_pos hL, dif_pos hL, dif_pos hL]
                have hm := map_add (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm)
                  (a.2.1 ⟨hL⟩) (b.2.1 ⟨hL⟩)
                cases meshNeg (i, l)
                · exact hm
                · exact (congrArg Neg.neg hm).trans (neg_add _ _)
              · rw [dif_neg hL, dif_neg hL, dif_neg hL, add_zero]
          · split
            · exact (add_zero 0).symm
            · next j hp => exact map_add (gP (i, l) j hp) (a.2.2 j ⟨hp⟩) (b.2.2 j ⟨hp⟩)
        intros; abel
      map_smul' := fun r a => by
        dsimp only [RingHom.id_apply]; rw [smul_sub, smul_add]; congr 1
        · congr 1
          · by_cases hR : l.1 + 1 < h
            · rw [dif_pos hR, dif_pos hR]; exact map_smul _ r (a.1 ⟨hR⟩)
            · rw [dif_neg hR, dif_neg hR, smul_zero]
          · by_cases hL : 0 < l.1
            · rw [dif_pos hL, dif_pos hL]
              have hm :=
                map_smul (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm) r (a.2.1 ⟨hL⟩)
              cases meshNeg (i, l)
              · exact hm
              · exact (congrArg Neg.neg hm).trans (smul_neg _ _).symm
            · rw [dif_neg hL, dif_neg hL, smul_zero]
        · split
          · exact (smul_zero r).symm
          · next j hp => exact map_smul (gP (i, l) j hp) r (a.2.2 j ⟨hp⟩) }
  have hιM_inj : Function.Injective ιM := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    exact hinj x (fun hR => congrFun (congrArg Prod.fst hx) ⟨hR⟩)
      (fun hL => congrFun (congrArg (fun p => p.2.1) hx) ⟨hL⟩)
      (fun j hp => congrFun (congrFun (congrArg (fun p => p.2.2) hx) j) ⟨hp⟩)
  have hπM_surj : Function.Surjective πM := fun z => by
    rcases hsurj z with ⟨yR, yL, yP, he⟩
    exact ⟨(fun hR => yR hR.1, fun hL => yL hL.1, fun j hp => yP j hp.1),
      (show πM _ = _ from rfl).trans he⟩
  have hMid_dim : Module.finrank K Mid = Module.finrank K (obj (Sum.inr (i, l))) +
      Module.finrank K (obj (Sum.inr (sh i, l))) := by
    rw [Module.finrank_prod, Module.finrank_prod, ← add_assoc]
    have dR : Module.finrank K TR =
        if hR : l.1 + 1 < h then (btW T i ⟨l.1 + 1, hR⟩).2.length + 1 else 0 := by
      refine (plift_finrank K (P := l.1 + 1 < h)
        (M := fun hR => obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)))).trans ?_
      by_cases hR : l.1 + 1 < h <;> simp only [hR, ↓reduceDIte]
      exact (Module.finrank_pi (R := K)).trans (Fintype.card_fin _)
    have dL : Module.finrank K TL =
        if hL : 0 < l.1 then (btW T (sh i) lSub).2.length + 1 else 0 := by
      refine (plift_finrank K (P := 0 < l.1)
        (M := fun _ => obj (Sum.inr (sh i, lSub)))).trans ?_
      by_cases hL : 0 < l.1 <;> simp only [hL, ↓reduceDIte]
      exact (Module.finrank_pi (R := K)).trans (Fintype.card_fin _)
    have dP : Module.finrank K TP =
        match pMid (i, l) with | none => 0 | some j => Module.finrank K (btProj K T j) := by
      have hpo : ∃ o, pMid (i, l) = o := ⟨_, rfl⟩
      rcases hpo with ⟨_ | j, hp⟩
      · have : Subsingleton TP := ⟨fun _ _ => funext fun _ => funext fun h' =>
          nomatch hp.symm.trans h'.1⟩
        exact Module.finrank_zero_of_subsingleton.trans (by simp only [hp])
      · let eqTP : TP ≃ₗ[K] btProj K T j :=
          { toFun := fun f => f j ⟨hp⟩
            invFun := fun v _ hp' => Option.some.inj (hp.symm.trans hp'.1) ▸ v
            left_inv := fun _ => funext fun _ => funext fun hp' => by
              cases Option.some.inj (hp.symm.trans hp'.1); rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        refine (LinearEquiv.finrank_eq eqTP).trans ?_
        cases hp' : pMid (i, l) with
        | none => exact nomatch hp.symm.trans hp'
        | some j' => cases Option.some.inj (hp.symm.trans hp'); rfl
    have hdim' : (if hR : l.1 + 1 < h then (btW T i ⟨l.1 + 1, hR⟩).2.length + 1 else 0) +
        (if hL : 0 < l.1 then (btW T (sh i) lSub).2.length + 1 else 0) +
        (match pMid (i, l) with
          | none => 0 | some j => Module.finrank K (btProj K T j)) =
        ((btW T i l).2.length + 1) + ((btW T (sh i) l).2.length + 1) := hdim
    rw [dR, dL, dP, hdim']; simp [obj]
  have hker_πM : LinearMap.ker πM = LinearMap.range ιM := by
    let ιK := ιM.restrictScalars K; let πK := πM.restrictScalars K
    have hkK : LinearMap.ker πK = LinearMap.range ιK :=
      (Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨x, rfl⟩; exact (show πK (ιK x) = _ from rfl).trans (hcomp x)) (by
        have h1 := LinearMap.finrank_range_add_finrank_ker πK
        have hιK : Function.Injective ιK := hιM_inj
        rw [show LinearMap.range πK = ⊤ from LinearMap.range_eq_top.mpr hπM_surj,
          finrank_top, hMid_dim] at h1
        rw [LinearMap.finrank_range_of_inj hιK]; omega)).symm
    exact Submodule.ext fun m => SetLike.ext_iff.mp hkK m
  have hVloc : IsLocalRing (Module.End Alg (obj (Sum.inr (sh i, l)))) :=
    isSplitLocalAlg_isLocalRing (hobj_loc (Sum.inr (sh i, l)))
  have hnonsplit : ¬ ∃ sec : obj (Sum.inr (sh i, l)) →ₗ[Alg] Mid, πM.comp sec = LinearMap.id :=
    by rintro ⟨sec, hsec⟩
       let _ := hVloc
       have hnf : ∀ (y : Fin e ⊕ (Fin e × Fin h)), y ≠ Sum.inr (sh i, l) →
           ∀ (a : obj (Sum.inr (sh i, l)) →ₗ[Alg] obj y)
             (b : obj y →ₗ[Alg] obj (Sum.inr (sh i, l))),
           ¬ IsUnit (b.comp a : Module.End Alg (obj (Sum.inr (sh i, l)))) :=
         fun y hne a b ⟨u, hu⟩ => hne (hobj_ni (Sum.inr (sh i, l)) y
           (hiso_of_ret (isSplitLocalAlg_isLocalRing (hobj_loc (Sum.inr (sh i, l))))
             (isSplitLocalAlg_isLocalRing (hobj_loc y)) a
             ((u.inv : Module.End Alg (obj (Sum.inr (sh i, l)))).comp b) (by
               change (u.inv * (b.comp a : Module.End Alg _) : Module.End Alg _) = 1
               rw [← hu]; exact u.inv_val))).symm
       have hns2 : ∀ f₁ f₂ : Module.End Alg (obj (Sum.inr (sh i, l))),
           ¬ IsUnit f₁ → ¬ IsUnit f₂ → ¬ IsUnit (f₁ + f₂) := fun f₁ f₂ a1 a2 ⟨u, hu⟩ => by
         have h1 : f₁ * ↑u⁻¹ + f₂ * ↑u⁻¹ = 1 := by
           rw [← add_mul, ← hu]; exact u.val_inv
         rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with g1 | g2
         · exact a1 (by simpa only [mul_assoc, Units.inv_mul, mul_one] using g1.mul u.isUnit)
         · exact a2 (by simpa only [mul_assoc, Units.inv_mul, mul_one] using g2.mul u.isUnit)
       let eR : Module.End Alg (obj (Sum.inr (sh i, l))) :=
         if hR : l.1 + 1 < h then (fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)).comp
           ((LinearMap.proj (PLift.up hR)).comp ((LinearMap.fst Alg TR (TL × TP)).comp sec))
         else 0
       let eL : Module.End Alg (obj (Sum.inr (sh i, l))) :=
         if hL : 0 < l.1 then
           let g0 := (fR (sh i) lSub l (Nat.sub_add_cancel hL).symm).comp
             ((LinearMap.proj (PLift.up hL)).comp
               ((LinearMap.fst Alg TL TP).comp ((LinearMap.snd Alg TR (TL × TP)).comp sec)))
           if meshNeg (i, l) then -g0 else g0 else 0
       let eP : Module.End Alg (obj (Sum.inr (sh i, l))) :=
         match hp : pMid (i, l) with
         | none => 0
         | some j => -(gP (i, l) j hp).comp
             ((LinearMap.proj (PLift.up hp)).comp ((LinearMap.proj j).comp
               ((LinearMap.snd Alg TL TP).comp ((LinearMap.snd Alg TR (TL × TP)).comp sec))))
       have heq1 : eR + eL + eP = 1 := LinearMap.ext fun z => by
         have hsz : πM (sec z) = z := LinearMap.congr_fun hsec z
         refine Eq.trans ?_ hsz
         change eR z + eL z + eP z = πM (sec z)
         dsimp only [πM, LinearMap.coe_mk, AddHom.coe_mk]; rw [sub_eq_add_neg]; congr 1
         · congr 1
           · dsimp only [eR]; by_cases hR : l.1 + 1 < h <;> simp [hR]
           · dsimp only [eL]; by_cases hL : 0 < l.1 <;> cases meshNeg (i, l) <;> simp [hL]
         · dsimp only [eP]; split <;> simp
       refine hns2 _ _ (hns2 _ _ ?_ ?_) ?_ (heq1.symm ▸ isUnit_one)
       · dsimp only [eR]; split_ifs with hR
         · exact hnf _ (fun he => by
             have h0 := congrArg (fun p => p.2.1) (Sum.inr.inj he)
             change l.1 + 1 = l.1 at h0; omega) _ _
         · exact not_isUnit_zero
       · dsimp only [eL]; by_cases hL : 0 < l.1
         · rw [dif_pos hL]
           have hneL : (Sum.inr (sh i, lSub) : Fin e ⊕ (Fin e × Fin h)) ≠
               Sum.inr (sh i, l) := fun he => by
             have h0 := congrArg (fun p : Fin e × Fin h => p.2.1) (Sum.inr.inj he)
             change l.1 - 1 = l.1 at h0; omega
           by_cases hm : meshNeg (i, l) = true <;> simp only [hm, ↓reduceIte]
           · exact fun hu => hnf _ hneL _ _ (by simpa only [neg_neg] using hu.neg)
           · exact hnf _ hneL _ _
         · rw [dif_neg hL]; exact not_isUnit_zero
       · dsimp only [eP]; split
         · exact not_isUnit_zero
         · next j hp =>
           exact fun hu => hnf (Sum.inl j) (by simp) _ (gP (i, l) j hp)
             (by simpa only [neg_neg] using hu.neg)
  have hrad_M : ∀ ψ : Module.End Alg (obj (Sum.inr (i, l))), ¬ IsUnit ψ →
      ∃ f : Mid →ₗ[Alg] obj (Sum.inr (i, l)), f.comp ιM = ψ :=
    btMesh_AR_radFac K T i l TP
      ((LinearMap.snd Alg TL TP).comp ((LinearMap.snd Alg TR (TL × TP)).comp ιM))
      ιM (fun _ => rfl)
  have hπM_ap : ∀ m : Mid, πM m =
      (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (m.1 ⟨hR⟩) else 0) +
      (if hL : 0 < l.1 then
        let w := fR (sh i) lSub l (Nat.sub_add_cancel hL).symm (m.2.1 ⟨hL⟩)
        if meshNeg (i, l) then -w else w else 0) -
      (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (m.2.2 j ⟨hp⟩)) :=
    fun _ => rfl
  clear_value πM
  clear hdim hcomp hsurj
  rcases btHeller_almostSplit K T i l (LinearEquiv.refl Alg _) (LinearEquiv.refl Alg _)
    hVloc ιM πM hιM_inj hπM_surj hker_πM hnonsplit hrad_M with ⟨hlas, hras⟩
  refine ⟨fun yR yL yP h0 => by
      let m0 : Mid := (fun hR => yR hR.1, fun hL => yL hL.1, fun j hp => yP j hp.1)
      have hm0 : m0 ∈ LinearMap.ker πM := (hπM_ap m0).trans h0
      rcases (hker_πM ▸ hm0 : m0 ∈ LinearMap.range ιM) with ⟨x, hx⟩
      exact ⟨x, fun hR => congrFun (congrArg Prod.fst hx) ⟨hR⟩,
        fun hL => congrFun (congrArg (fun p => p.2.1) hx) ⟨hL⟩,
        fun j hp => congrFun (congrFun (congrArg (fun p => p.2.2) hx) j) ⟨hp⟩⟩,
    fun Y _ _ _ _ _ g hnr => by
      rcases hlas Y g hnr with ⟨f, hf⟩
      let inR : ∀ hR : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hR⟩)) →ₗ[Alg] Mid := fun _ =>
        { toFun := fun w => (fun _ => w, 0, 0)
          map_add' := fun _ _ => Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm)
          map_smul' := fun r _ =>
            Prod.ext rfl (Prod.ext (smul_zero r).symm (smul_zero r).symm) }
      let inL : ∀ _ : 0 < l.1, obj (Sum.inr (sh i, lSub)) →ₗ[Alg] Mid := fun _ =>
        { toFun := fun w => (0, fun _ => w, 0)
          map_add' := fun _ _ => Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun r _ =>
            Prod.ext (smul_zero r).symm (Prod.ext rfl (smul_zero r).symm) }
      let inP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j) →ₗ[Alg] Mid := fun j hp =>
        { toFun := fun w => (0, 0, fun _ hp' => Option.some.inj (hp.symm.trans hp'.1) ▸ w)
          map_add' := fun _ _ => Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm
            (funext fun _ => funext fun hp' => by
              cases Option.some.inj (hp.symm.trans hp'.1); rfl))
          map_smul' := fun r _ => Prod.ext (smul_zero r).symm (Prod.ext (smul_zero r).symm
            (funext fun _ => funext fun hp' => by
              cases Option.some.inj (hp.symm.trans hp'.1); rfl)) }
      refine ⟨fun hR => f.comp (inR hR), fun hL => f.comp (inL hL),
        fun j hp => f.comp (inP j hp), fun x => ?_⟩
      rw [← LinearMap.congr_fun hf x]; dsimp only [LinearMap.comp_apply]
      have hsp : (if hR : l.1 + 1 < h then inR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
          (if hL : 0 < l.1 then inL hL (fL i l hL x) else 0) +
          (match hp : pMid (i, l) with
            | none => (0 : Mid) | some j => inP j hp (fP (i, l) j hp x)) = ιM x :=
        Prod.ext (funext fun ⟨hR⟩ => by
          have zL : ((if hL : 0 < l.1 then inL hL (fL i l hL x) else 0) : Mid).1 = 0 := by
            by_cases hL : 0 < l.1 <;> [rw [dif_pos hL]; rw [dif_neg hL]] <;> rfl
          have zP : (match hp : pMid (i, l) with
              | none => (0 : Mid) | some j => inP j hp (fP (i, l) j hp x)).1 = 0 := by
            split <;> rfl
          change (_ + _ + _ : TR) ⟨hR⟩ = _
          rw [zL, zP, add_zero, add_zero, dif_pos hR]; rfl)
          (Prod.ext (funext fun ⟨hL⟩ => by
            have zR : ((if hR : l.1 + 1 < h then
                inR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) : Mid).2.1 = 0 := by
              by_cases hR : l.1 + 1 < h <;> [rw [dif_pos hR]; rw [dif_neg hR]] <;> rfl
            have zP : (match hp : pMid (i, l) with
                | none => (0 : Mid) | some j => inP j hp (fP (i, l) j hp x)).2.1 = 0 := by
              split <;> rfl
            change (_ + _ + _ : TL) ⟨hL⟩ = _
            rw [zR, zP, zero_add, add_zero, dif_pos hL]; rfl)
            (funext fun j' => funext fun ⟨hp'⟩ => by
              have zR : ((if hR : l.1 + 1 < h then
                  inR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) : Mid).2.2 = 0 := by
                by_cases hR : l.1 + 1 < h <;> [rw [dif_pos hR]; rw [dif_neg hR]] <;> rfl
              have zL : ((if hL : 0 < l.1 then
                  inL hL (fL i l hL x) else 0) : Mid).2.2 = 0 := by
                by_cases hL : 0 < l.1 <;> [rw [dif_pos hL]; rw [dif_neg hL]] <;> rfl
              change (_ + _ + _ : TP) j' ⟨hp'⟩ = _
              rw [zR, zL, zero_add, zero_add]
              split
              · next h0 => exact nomatch hp'.symm.trans h0
              · next j0 h0 => cases Option.some.inj (hp'.symm.trans h0); rfl))
      rw [← hsp, map_add, map_add]; congr 1
      · congr 1
        · split_ifs <;> simp only [map_zero]
        · split_ifs <;> simp only [map_zero]
      · split <;> simp only [map_zero],
    fun Y _ _ _ _ _ g hns => by
      rcases hras Y g hns with ⟨f, hf⟩
      exact ⟨fun hR => (LinearMap.proj (PLift.up hR)).comp
          ((LinearMap.fst Alg TR (TL × TP)).comp f),
        fun hL => (LinearMap.proj (PLift.up hL)).comp
          ((LinearMap.fst Alg TL TP).comp ((LinearMap.snd Alg TR (TL × TP)).comp f)),
        fun j hp => (LinearMap.proj (PLift.up hp)).comp ((LinearMap.proj j).comp
          ((LinearMap.snd Alg TL TP).comp ((LinearMap.snd Alg TR (TL × TP)).comp f))),
        fun z => (hπM_ap (f z)).symm.trans (LinearMap.congr_fun hf z)⟩,
    fun yR yL yP hs => hnonsplit ⟨{
      toFun := fun z => (fun r => yR r.1 z, fun r => yL r.1 z, fun j r => yP j r.1 z)
      map_add' := fun a b => Prod.ext (funext fun r => map_add (yR r.1) a b)
        (Prod.ext (funext fun r => map_add (yL r.1) a b)
          (funext fun j => funext fun r => map_add (yP j r.1) a b))
      map_smul' := fun c a => Prod.ext (funext fun r => map_smul (yR r.1) c a)
        (Prod.ext (funext fun r => map_smul (yL r.1) c a)
          (funext fun j => funext fun r => map_smul (yP j r.1) c a)) },
      LinearMap.ext fun z => (hπM_ap _).trans (hs z)⟩⟩

private noncomputable def regEndAlgEquivMop (K B : Type u) [Field K] [Ring B] [Algebra K B]
    {M : Type u} [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
    (eB : B ≃ₗ[B] M) : Module.End B M ≃ₐ[K] Bᵐᵒᵖ where
  toFun φ := MulOpposite.op (eB.symm (φ (eB 1)))
  invFun z :=
    { toFun := fun m => eB (eB.symm m * z.unop)
      map_add' := fun x y => by rw [map_add, add_mul, map_add]
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        rw [map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul, map_smul] }
  left_inv φ := LinearMap.ext fun m => by
    change eB (eB.symm m * eB.symm (φ (eB 1))) = φ m
    rw [← smul_eq_mul, map_smul, eB.apply_symm_apply, ← map_smul, ← map_smul,
      smul_eq_mul, mul_one, eB.apply_symm_apply]
  right_inv z := MulOpposite.unop_injective (by
    change eB.symm (eB (eB.symm (eB 1) * z.unop)) = z.unop
    rw [eB.symm_apply_apply, eB.symm_apply_apply, one_mul])
  map_mul' φ₁ φ₂ := MulOpposite.unop_injective (by
    change eB.symm (φ₁ (φ₂ (eB 1))) = eB.symm (φ₂ (eB 1)) * eB.symm (φ₁ (eB 1))
    have h2 : φ₂ (eB 1) = eB.symm (φ₂ (eB 1)) • eB 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, eB.apply_symm_apply]
    conv_lhs => rw [h2]
    rw [map_smul, map_smul, smul_eq_mul])
  map_add' φ₁ φ₂ := MulOpposite.unop_injective (by
    change eB.symm (φ₁ (eB 1) + φ₂ (eB 1)) = eB.symm (φ₁ (eB 1)) + eB.symm (φ₂ (eB 1))
    exact map_add eB.symm _ _)
  commutes' c := MulOpposite.unop_injective (by
    change eB.symm (c • eB 1) = algebraMap K B c
    rw [← algebraMap_smul B c, map_smul, eB.symm_apply_apply, smul_eq_mul, mul_one])

private lemma btSoc_kill_str (K : Type u) [Field K] (T : BrauerTree)
    (s : BTStr T) (hs : btValid T s) (j : Fin T.numEdges) :
    let _ := btStrModInst K T s hs
    ∀ v : btStrSpace K s, btSoc K T j • v = 0 := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  let e := T.numEdges
  rcases btRel_basic K T with ⟨_, _, _, _, hAe_t, _, _, _, hadd, hsoc, _, _⟩
  rcases btDarts_basic T with ⟨_, hd_step, _, _, _⟩
  have hd0_col := (btD0s_spec T).1
  have hprev_per : ∀ d : T.tree.Dart, (btPrev T)^[T.valency d.fst] d = d := fun d =>
    (Function.Bijective.iterate (btNextEquiv T).bijective (T.valency d.fst)).1 (by
      change (T.nextDart)^[T.valency d.fst] _ = (T.nextDart)^[T.valency d.fst] d
      rw [(hval.2.2.2 d).1]
      have : ∀ c x, (T.nextDart)^[c] ((btPrev T)^[c] x) = x := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, btNext_prev]
      exact this _ d)
  have hsoc_kill : ∀ (s : BTStr T) (hs : btValid T s) (j : Fin e),
      let _ := btStrModInst K T s hs
      ∀ v : btStrSpace K s, btSoc K T j • v = 0 := fun s hs j => by
    let _ := btStrModInst K T s hs
    rcases btStrAct_gen K T s hs with ⟨_, hAf, _, _⟩
    let d := btD0s T j; let v₀ := T.valency d.fst
    have hcyc : ∀ c, 1 ≤ c → ∀ (v : btStrSpace K s) (q : Fin (s.2.length + 1)),
        (btCyc K T c ((btPrev T)^[c] d) • v) q ≠ 0 →
        ∃ hcq : c ≤ q.1,
          (∀ t (ht : t < c), s.2[q.1 - c + t]'(by have := q.2; omega) = false) ∧
          btDarts T s.1 s.2 q.1 = (btPrev T)^[c] d := by
      have hpf : ∀ m (x : T.tree.Dart), ((btPrev T)^[m] x).fst = x.fst := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; rw [Function.iterate_succ_apply']; exact ihm x
      have hc1 : ∀ x : T.tree.Dart, btCyc K T 1 x = btA K T x := fun x => by
        dsimp only [btCyc, brauerCyclePath]; rw [map_mul]
        refine (congrArg (btA K T x * ·) ?_).trans (hAe_t x)
        dsimp only [btCyc, brauerCyclePath, btE, btDIdx]; rw [Equiv.apply_symm_apply]
      intro c; induction c with
      | zero => intro h'; omega
      | succ c ih =>
        intro _ v q hnz
        have hcol : btColor T ((btPrev T)^[c + 1] d).fst = false := by
          rw [hpf]; exact hd0_col j
        have hcm : btCyc K T (c + 1) ((btPrev T)^[c + 1] d) =
            btA K T ((btPrev T)^[c + 1] d) * btCyc K T c ((btPrev T)^[c] d) := by
          have h1 := hadd 1 c ((btPrev T)^[c + 1] d)
          have hnx : T.nextDart ((btPrev T)^[c + 1] d) = (btPrev T)^[c] d := by
            rw [Function.iterate_succ_apply', btNext_prev]
          rw [Nat.add_comm 1 c, hc1, Function.iterate_one, hnx] at h1
          exact h1
        rw [hcm, mul_smul, hAf _ _ q hcol] at hnz
        by_cases hq : 0 < q.1
        · rw [dif_pos hq] at hnz
          by_cases hu : s.2[q.1 - 1]'(by have := q.2; omega) = false ∧
              (btPrev T)^[c + 1] d = btDarts T s.1 s.2 q.1
          · rw [if_pos hu] at hnz
            rcases Nat.eq_zero_or_pos c with rfl | hcp
            · exact ⟨hq, fun t ht =>
                (getElem_congr_idx (by omega)).trans hu.1, hu.2.symm⟩
            · rcases ih hcp v ⟨q.1 - 1, by have := q.2; omega⟩ hnz with ⟨hcq', h2, _⟩
              have hcq0 : c ≤ q.1 - 1 := hcq'
              exact ⟨by omega, fun t ht => by
                by_cases htc : t < c
                · exact (getElem_congr_idx (by
                    change q.1 - (c + 1) + t = q.1 - 1 - c + t; omega)).trans (h2 t htc)
                · exact (getElem_congr_idx (by omega)).trans hu.1, hu.2.symm⟩
          · rw [if_neg hu] at hnz; exact absurd rfl hnz
        · rw [dif_neg hq] at hnz; exact absurd rfl hnz
    intro _ v; ext q
    have hsd : btSoc K T j = btCyc K T v₀ d :=
      (congrArg (btSoc K T) (btDIdx_d0s T j).symm).trans (hsoc d).symm
    rw [Pi.zero_apply, hsd]; by_contra hnz
    have hv₀ : 1 ≤ v₀ := (hval.2.1 d.fst).2.2
    rw [show btCyc K T v₀ d = btCyc K T v₀ ((btPrev T)^[v₀] d) by rw [hprev_per d]] at hnz
    rcases hcyc v₀ hv₀ v q hnz with ⟨_, hall, hdq⟩
    have hfst : ∀ c ≤ v₀, (btDarts T s.1 s.2 (q.1 - c)).fst = (btDarts T s.1 s.2 q.1).fst := by
      intro c; induction c with
      | zero => intro _; rfl
      | succ c ih =>
        intro hc; have hs0 := hd_step s.1 s.2 (q.1 - (c + 1)) (by omega)
        rw [show q.1 - (c + 1) + 1 = q.1 - c by omega,
          show s.2[q.1 - (c + 1)]'(by omega) = false by
            convert hall (v₀ - (c + 1)) (by omega) using 2; omega] at hs0
        exact (congrArg (fun z : T.tree.Dart => z.fst) hs0).symm.trans (ih (by omega))
    have hbad := hs.2 (q.1 - v₀) v₀ false hv₀ (by omega) hall
    rw [hprev_per d] at hdq; simp only [btRunVert, hfst v₀ le_rfl, hdq] at hbad
    change v₀ < v₀ at hbad; omega
  exact hsoc_kill s hs j

private lemma btTube_nzHom_and_faithful (K : Type u) [Field K] (T : BrauerTree) :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    (∀ u : Fin T.numEdges × Fin (T.mult * T.numEdges),
      ∃ (j : Fin T.numEdges)
        (f : btTubeObj K T (Sum.inr u) →ₗ[BrauerTreeAlgebra K T] btTubeObj K T (Sum.inl j)),
        f ≠ 0) ∧
    (∀ {N : ℕ} (idx : Fin N → Fin T.numEdges ⊕ (Fin T.numEdges × Fin (T.mult * T.numEdges))),
      FaithfulSMul (BrauerTreeAlgebra K T) (∀ a : Fin N, btTubeObj K T (idx a)) ↔
      ∀ j : Fin T.numEdges, ∃ a : Fin N, idx a = Sum.inl j) := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let e := T.numEdges; let h := T.mult * e
  have hval := btValency_spec T
  let hw_val := (btW_spec T).2.1
  let obj : Fin e ⊕ (Fin e × Fin h) → Type u := btTubeObj K T
  let _ := btTubeAG K T; let _ := btTubeMK K T; let _ := btTubeMA K T; let _ := btTubeTw K T
  let _ : ∀ (i : Fin e) (l : Fin h),
      Module (BrauerTreeAlgebra K T) (btStrSpace K (btW T i l)) :=
    fun i l => btStrModInst K T (btW T i l) (hw_val i l)
  let _ : ∀ (i : Fin e) (l : Fin h),
      IsScalarTower K (BrauerTreeAlgebra K T) (btStrSpace K (btW T i l)) :=
    fun i l => btStrMod_tower K T (btW T i l) (hw_val i l)
  rcases btRel_basic K T with
    ⟨hidem, horth, hsum1, hsrc, hAe_t, heA, _, _, hadd, hsoc, hAsoc, _⟩
  have hsoc_ne : ∀ j : Fin e, btSoc K T j ≠ 0 := fun j h0 => one_ne_zero (α := K) (by
    have := congrArg (fun z => (btBasis K T).repr z (Sum.inr (Sum.inr j))) h0
    rw [show btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) from
      (btBasis_apply K T (Sum.inr (Sum.inr j))).symm,
      Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at this
    exact this)
  have hsoc_kill := btSoc_kill_str K T
  exact ⟨fun ⟨i, l⟩ => by
    let s := btW T i l; let hs := hw_val i l
    let q0 := btLeadRun true s.2
    rcases btLeadRun_spec true s.2 with ⟨hq_le, hq_all, hq_nx, _⟩
    let d := btDarts T s.1 s.2 q0; let j := btDIdx T d
    have hdj : btD0s T j = d :=
      (btDIdx_spec T d).2.2.2 (((btDarts_basic T).1 s.1 s.2 q0).trans hs.1)
    let qF : Fin (s.2.length + 1) := ⟨q0, by omega⟩
    let socP : btProj K T j :=
      ⟨btSoc K T j,
      ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩
    rcases btStrAct_gen K T s hs with ⟨hEs, hAfs, hAts, hmk⟩
    let fK : btStrSpace K s →ₗ[K] btProj K T j :=
      { toFun := fun v => v qF • socP
        map_add' := fun _ _ => add_smul _ _ _, map_smul' := fun _ _ => mul_smul _ _ _ }
    rcases hmk fK ⟨fun j' v => Subtype.ext (by
      dsimp [fK]; rw [hEs]; change _ = btE K T j' * (v qF • btSoc K T j)
      have hsoc_j : btCyc K T (T.valency (btD0s T j).fst) (btD0s T j) = btSoc K T j := by
        simpa only [btDIdx_d0s] using hsoc (btD0s T j)
      rw [mul_smul_comm, ← hsoc_j]
      have hcyc_sp : btCyc K T (T.valency (btD0s T j).fst) (btD0s T j) =
          btA K T (btD0s T j) * btCyc K T (T.valency (btD0s T j).fst - 1)
            (T.nextDart (btD0s T j)) := by
        have hv := (hval.2.1 (btD0s T j).fst).2.2
        have h1 := hadd 1 (T.valency (btD0s T j).fst - 1) (btD0s T j)
        have hc1 : btCyc K T 1 (btD0s T j) = btA K T (btD0s T j) := by
          dsimp only [btCyc, brauerCyclePath]; rw [map_mul]
          change btA K T (btD0s T j) * _ = _
          simpa [btE, btDIdx, (btEdgeEquiv T).apply_symm_apply] using hAe_t (btD0s T j)
        rw [show 1 + (T.valency (btD0s T j).fst - 1) = T.valency (btD0s T j).fst by omega,
          hc1, Function.iterate_one] at h1; exact h1
      by_cases hjj : j' = j
      · subst hjj
        have hsrc_j : btE K T j * btA K T (btD0s T j) = btA K T (btD0s T j) := by
          have h0 := hsrc (btD0s T j); rwa [btDIdx_d0s T j] at h0
        rw [if_pos hdj.symm, hcyc_sp, ← mul_assoc, hsrc_j, ← hcyc_sp, hsoc_j]
      · rw [if_neg fun he => hjj (by
            change j' = btDIdx T d; rw [show d = btD0s T j' from he]
            exact (btDIdx_d0s T j').symm),
          hcyc_sp, ← mul_assoc, heA j' (btD0s T j) (by rwa [btDIdx_d0s]),
          zero_mul, smul_zero, zero_smul]),
      fun d' v => Subtype.ext (by
        dsimp [fK]; change _ • btSoc K T j = btA K T d' * (v qF • btSoc K T j)
        rw [mul_smul_comm, (hAsoc j d').1, smul_zero]
        have h0 : (btA K T d' • v) qF = 0 := by
          cases hcd : btColor T d'.fst
          · rw [hAfs d' v qF hcd]; split_ifs with g1 g2
            · exact absurd (g2.1.symm.trans (hq_all (q0 - 1) (by dsimp [qF] at g1; omega)))
                Bool.false_ne_true
            · rfl
            · rfl
          · rw [hAts d' v qF hcd]; split_ifs with g1 g2
            · exact False.elim (Bool.false_ne_true ((hq_nx g1).symm.trans g2.1))
            · rfl
            · rfl
        rw [h0, zero_smul])⟩ with ⟨g, hg⟩
    exact ⟨j, g, fun h0 => hsoc_ne j (by
      have := congrArg Subtype.val (LinearMap.congr_fun h0 (Pi.single qF 1))
      rw [hg] at this; simpa [fK, socP] using this)⟩,
    fun {N} idx => ⟨fun hf j => Classical.byContradiction fun hnj =>
      hsoc_ne j (hf.eq_of_smul_eq_smul fun g => funext fun a => by
        simp only [Pi.smul_apply, zero_smul]
        have hsocA : ∀ d' : T.tree.Dart, btSoc K T j * btA K T d' = 0 :=
          fun d' => (hAsoc j d').2
        have hxa : ∃ z, idx a = z := ⟨idx a, rfl⟩
        rcases hxa with ⟨i | u, hx⟩
        · have hij : j ≠ i := fun he => hnj ⟨a, hx.trans (congrArg Sum.inl he.symm)⟩
          refine (show ∀ (z : Fin e ⊕ (Fin e × Fin h)) (va : obj z),
              z = Sum.inl i → btSoc K T j • va = 0 from ?_) (idx a) (g a) hx
          rintro _ va rfl; apply Subtype.ext
          change btSoc K T j * va.1 = 0
          have hcyc1 : ∀ d' : T.tree.Dart, btCyc K T 1 d' = btA K T d' := fun d' => by
            dsimp only [btCyc, brauerCyclePath]; rw [map_mul]; change btA K T d' * _ = _
            simpa [btE, btDIdx, (btEdgeEquiv T).apply_symm_apply] using hAe_t d'
          have hkb : ∀ b : BTIdx T, btSoc K T j * (btBasis K T b * btE K T i) = 0 := fun b =>
            by rw [btBasis_apply, ← mul_assoc]; rcases b with i' | ⟨d', k'⟩ | i'
               · by_cases h1 : i' = i
                 · subst h1; change btSoc K T j * btE K T i' * _ = 0
                   have hse : btSoc K T j * btE K T i' = 0 :=
                     (btBVec_mul_e K T (Sum.inr (Sum.inr j)) i').2 hij
                   rw [hse, zero_mul]
                 · rw [mul_assoc]; change _ * (btE K T i' * btE K T i) = 0
                   rw [horth _ _ h1, mul_zero]
               · change btSoc K T j * btCyc K T (k'.1 + 1) d' * _ = 0
                 have hsp : btCyc K T (k'.1 + 1) d' =
                     btA K T d' * btCyc K T k'.1 (T.nextDart d') := by
                   have h1 := hadd 1 k'.1 d'
                   rw [Nat.add_comm 1 k'.1, hcyc1 d', Function.iterate_one] at h1; exact h1
                 rw [hsp, ← mul_assoc, hsocA, zero_mul, zero_mul]
               · change btSoc K T j * btSoc K T i' * _ = 0
                 have hv := (hval.2.1 (btD0s T i').fst).2.2
                 have hsoc_i : btCyc K T (T.valency (btD0s T i').fst) (btD0s T i') =
                     btSoc K T i' := by simpa only [btDIdx_d0s] using hsoc (btD0s T i')
                 have hsp : btCyc K T (T.valency (btD0s T i').fst) (btD0s T i') =
                     btA K T (btD0s T i') * btCyc K T (T.valency (btD0s T i').fst - 1)
                       (T.nextDart (btD0s T i')) := by
                   have h1 := hadd 1 (T.valency (btD0s T i').fst - 1) (btD0s T i')
                   rw [show 1 + (T.valency (btD0s T i').fst - 1) =
                       T.valency (btD0s T i').fst by omega, hcyc1, Function.iterate_one] at h1
                   exact h1
                 rw [← hsoc_i, hsp, ← mul_assoc, hsocA, zero_mul, zero_mul]
          rw [← (mem_leftProjIdeal_of_idem (hidem i) va.1).mp va.2]
          have hva : va.1 = ∑ b : BTIdx T, (btBasis K T).repr va.1 b • btBasis K T b :=
            ((btBasis K T).sum_repr va.1).symm
          rw [hva, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_eq_zero fun b _ => by
            rw [smul_mul_assoc, mul_smul_comm, hkb b, smul_zero]
        · exact (show ∀ (z : Fin e ⊕ (Fin e × Fin h)) (va : obj z),
              z = Sum.inr u → btSoc K T j • va = 0 from by
            rintro _ va rfl; exact hsoc_kill _ (hw_val u.1 u.2) j va) (idx a) (g a) hx),
    fun hall => ⟨fun {b₁ b₂} hb => sub_eq_zero.mp (by
      let b := b₁ - b₂
      have hb0 : ∀ g : ∀ a : Fin N, obj (idx a), b • g = 0 := fun g => by
        rw [sub_smul, hb g, sub_self]
      have hbe : ∀ j : Fin e, b * btE K T j = 0 := fun j => by
        rcases hall j with ⟨a, ha⟩
        let eP : btProj K T j :=
          ⟨btE K T j, (mem_leftProjIdeal_of_idem (hidem j) _).mpr (hidem j)⟩
        have h1 := congrFun (hb0 fun a' => if h' : a' = a then (h' ▸ ha.symm) ▸ eP else 0) a
        simp only [Pi.smul_apply, Pi.zero_apply, ↓reduceDIte] at h1
        have : ∀ (x : Fin e ⊕ (Fin e × Fin h)) (hx : Sum.inl j = x),
            b • (hx ▸ eP : obj x) = 0 → b * btE K T j = 0 := by
          rintro _ rfl h2; exact congrArg Subtype.val h2
        exact this (idx a) ha.symm h1
      change b = 0; rw [← mul_one b, ← hsum1, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ => hbe j)⟩⟩⟩

private lemma btTube_projCover (K : Type u) [Field K] (T : BrauerTree)
    (N : Type u) [AddCommGroup N] [Module K N] [Module (BrauerTreeAlgebra K T) N]
    [IsScalarTower K (BrauerTreeAlgebra K T) N] [FiniteDimensional K N] :
    let _ := btTubeAG K T; let _ := btTubeMA K T
    ∃ (k : ℕ) (pIdx : Fin k → Fin T.numEdges)
      (π : (∀ q : Fin k, btTubeObj K T (Sum.inl (pIdx q))) →ₗ[BrauerTreeAlgebra K T] N),
      Function.Surjective π := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btTubeAG K T; let _ := btTubeMA K T
  rcases btRel_basic K T with ⟨hidem, _, hsum1, _, _, _, _, _, _, _, _, _⟩
  let e := T.numEdges
  let v := Module.finBasis K N
  let m := Module.finrank K N
  let pIdx : Fin (m * e) → Fin e := fun q => (finProdFinEquiv.symm q).2
  refine ⟨m * e, pIdx,
    { toFun := fun f => ∑ q : Fin (m * e), (f q).1 • v (finProdFinEquiv.symm q).1
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => add_smul (a q).1 (b q).1 _
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => mul_smul r (a q).1 _ }, fun y => ?_⟩
  refine ⟨fun q => (v.repr y (finProdFinEquiv.symm q).1) •
    (⟨btE K T (pIdx q),
      (mem_leftProjIdeal_of_idem (hidem (pIdx q)) _).mpr (hidem (pIdx q))⟩ :
      btProj K T (pIdx q)), ?_⟩
  trans ∑ p : Fin m × Fin e, (v.repr y p.1 • btE K T p.2) • v p.1
  · change (∑ q : Fin (m * e), _) = _
    rw [← (finProdFinEquiv (m := m) (n := e)).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pIdx, finProdFinEquiv.symm_apply_apply, SetLike.val_smul_of_tower]
  · rw [Fintype.sum_prod_type]
    trans ∑ a : Fin m, v.repr y a • v a
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [smul_assoc, ← Finset.smul_sum]
      rw [← Finset.sum_smul, hsum1, one_smul]
    · exact v.sum_repr y

private lemma btTube_cartan_det (K : Type u) [Field K] (T : BrauerTree)
    (hobj_loc : let _ := btTubeAG K T; let _ := btTubeMK K T
      let _ := btTubeMA K T; let _ := btTubeTw K T
      ∀ x, IsSplitLocalAlg K (Module.End (BrauerTreeAlgebra K T) (btTubeObj K T x)))
    (hobj_ni : let _ := btTubeAG K T; let _ := btTubeMA K T
      ∀ x y, Nonempty (btTubeObj K T x ≃ₗ[BrauerTreeAlgebra K T] btTubeObj K T y) → x = y)
    (hiso_of_ret : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
      [Module (BrauerTreeAlgebra K T) X] [Module (BrauerTreeAlgebra K T) Y],
      IsLocalRing (Module.End (BrauerTreeAlgebra K T) X) →
      IsLocalRing (Module.End (BrauerTreeAlgebra K T) Y) →
      ∀ (f : X →ₗ[BrauerTreeAlgebra K T] Y) (g : Y →ₗ[BrauerTreeAlgebra K T] X),
        g.comp f = LinearMap.id → Nonempty (X ≃ₗ[BrauerTreeAlgebra K T] Y))
    (pMid : Fin T.numEdges × Fin (T.mult * T.numEdges) → Option (Fin T.numEdges))
    (hpMid_iff : ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j))
    (hRad_v : ∀ j, btValid T (btRadP T (btD0s T j)))
    (hTop_v : ∀ j, btValid T (btTopP T (btD0s T j)))
    (fPj : ∀ j, let _ := btStrModInst K T _ (hRad_v j)
      btStrSpace K (btRadP T (btD0s T j)) →ₗ[BrauerTreeAlgebra K T] btProj K T j)
    (gPj : ∀ j, let _ := btStrModInst K T _ (hTop_v j)
      btProj K T j →ₗ[BrauerTreeAlgebra K T] btStrSpace K (btTopP T (btD0s T j)))
    (hfPj_inj : ∀ j, Function.Injective (fPj j))
    (hgfPj : ∀ j (v : btStrSpace K (btRadP T (btD0s T j)))
      (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      let d := btD0s T j; let v₀ := T.valency d.fst; let v₁ := T.valency d.snd
      gPj j (fPj j v) q =
        if v₁ ≤ q.1 then v ⟨q.1 - v₁, by
          have hq2 := q.2; simp only [btRadP, btTopP, List.length_append,
            List.length_replicate] at hq2 ⊢
          have := ((btValency_spec T).2.1 d.fst).2.2
          have := ((btValency_spec T).2.1 d.snd).2.2; dsimp [v₀, v₁] at *; omega⟩
        else if h1 : q.1 + 1 < v₁ then v ⟨v₀ + q.1, by
          have hv0p := ((btValency_spec T).2.1 d.fst).2.2
          have hv1p := ((btValency_spec T).2.1 d.snd).2.2
          change v₀ + q.1 < (List.replicate (v₀ - 1) false ++
            List.replicate (v₁ - 1) true).length + 1
          rw [List.length_append, List.length_replicate, List.length_replicate]; omega⟩
        else 0)
    (hgPj_surj : ∀ (j : Fin T.numEdges) (q : Fin ((btTopP T (btD0s T j)).2.length + 1)),
      ∃ y : btProj K T j, gPj j y = Pi.single q 1) :
    let _ := btTubeAG K T; let _ := btTubeMK K T
    let _ := btTubeMA K T; let _ := btTubeTw K T
    (Matrix.of fun x y : Fin T.numEdges ⊕ (Fin T.numEdges × Fin (T.mult * T.numEdges)) =>
      (Module.finrank K (btTubeObj K T x →ₗ[BrauerTreeAlgebra K T] btTubeObj K T y) : ℤ)).det =
      1 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let e := T.numEdges; let h := T.mult * e; have he : 0 < e := (btValency_spec T).1
  let obj : Fin e ⊕ (Fin e × Fin h) → Type u := btTubeObj K T
  let instAG := btTubeAG K T; let instMK := btTubeMK K T
  let instMA := btTubeMA K T; let instTw := btTubeTw K T; let instFD := btTubeFD K T
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  have hP_hom := (btProj_spec K T).2.1
  let fR := btTubeFR K T; let fL := btTubeFL K T
  let fP := btTubeFP K T pMid hpMid_iff hRad_v fPj
  let gP := btTubeGP K T pMid hpMid_iff hTop_v gPj
  let meshNeg (u : Fin e × Fin h) : Bool := !(pMid u).isSome
  have hmesh_all := btMesh_all K T pMid hpMid_iff hRad_v hTop_v fPj gPj hfPj_inj hgfPj hgPj_surj
  have hmesh_AR := btMesh_AR K T hobj_loc hobj_ni pMid hpMid_iff hRad_v hTop_v
    fPj gPj hfPj_inj hgfPj hgPj_surj
  exact btCartan_det_of_meshRel T
    (fun x y => (Module.finrank K (obj x →ₗ[BrauerTreeAlgebra K T] obj y) : ℤ)) pMid
    (fun i j => by
      dsimp only [obj]; rw [hP_hom i j, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rfl
      · exact Nat.cast_zero)
    (btMesh_hom_rel he obj instAG instMK instMA instTw instFD hobj_loc hobj_ni
      (fun h1 h2 f g hgf => hiso_of_ret h1 h2 f g hgf) pMid meshNeg fR fL fP gP
      (fun i l => (hmesh_all i l).1)
      (fun i l x => Eq.trans (by
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next _ h2 => cases Option.some.inj (h1.symm.trans h2); rfl) ((hmesh_all i l).2.2.1 x))
      (fun i l yR yL yP h0 => (hmesh_AR i l).1 yR yL yP (Eq.trans (by
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next _ h2 => cases Option.some.inj (h1.symm.trans h2); rfl) h0))
      (fun i l Y _ _ _ _ _ g hns => by
        rcases (hmesh_AR i l).2.2.1 Y g hns with ⟨βR, βL, βP, hβ⟩
        refine ⟨βR, βL, βP, fun z => Eq.trans ?_ (hβ z)⟩
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next _ h2 => cases Option.some.inj (h1.symm.trans h2); rfl)
      (fun i l yR yL yP hall => (hmesh_AR i l).2.2.2 yR yL yP fun z =>
        Eq.trans (by
          congr 1; split
          · next h1 =>
            split
            · rfl
            · next _ h2 => exact nomatch h1.symm.trans h2
          · next j h1 =>
            split
            · next h2 => exact nomatch h1.symm.trans h2
            · next _ h2 => cases Option.some.inj (h1.symm.trans h2); rfl) (hall z)))

private lemma brauerSplitStableTube_exists (K : Type u) [Field K] (T : BrauerTree) :
    ∃ ST : SplitStableTube K (BrauerTreeAlgebra K T) T.numEdges (T.mult * T.numEdges),
      let _ := btTubeAG K T; let _ := btTubeMA K T
      let _ := ST.instAG; let _ := ST.instModA
      Nonempty (∀ x, btTubeObj K T x ≃ₗ[BrauerTreeAlgebra K T] ST.obj x) := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  have hval := btValency_spec T
  let e := T.numEdges; let h := T.mult * e; let he : 0 < e := (btValency_spec T).1
  let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
  let hw := btW_spec T
  have hh : 0 < h := hw.1
  let hw_val := hw.2.1; let hw_ru := hw.2.2.1
  let hw_ld := hw.2.2.2.2.2.1; let hw_inj := hw.2.2.2.2.2.2.1
  let hw_radU := hw.2.2.2.2.2.2.2.1; let hw_radTop := hw.2.2.2.2.2.2.2.2
  rcases btProj_spec K T with ⟨hP_dim, hP_hom, hP_loc, hP_ni, hP_rad⟩
  rcases btRel_basic K T with ⟨hidem, _, _, _, _, _, _, _, _, _, _, _⟩
  have hsoc_ne : ∀ j : Fin e, btSoc K T j ≠ 0 := fun j h0 => one_ne_zero (α := K) (by
    have := congrArg (fun z => (btBasis K T).repr z (Sum.inr (Sum.inr j))) h0
    rw [show btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) from
      (btBasis_apply K T (Sum.inr (Sum.inr j))).symm,
      Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at this
    exact this)
  have hsoc_kill := btSoc_kill_str K T
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  rcases btD0s_spec T with ⟨hd0_col, hd0_inj, _, _, hd0_idx⟩
  have hiso_of_ret : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module Alg X]
      [Module Alg Y], IsLocalRing (Module.End Alg X) → IsLocalRing (Module.End Alg Y) →
      ∀ (g : X →ₗ[Alg] Y) (r : Y →ₗ[Alg] X), r.comp g = LinearMap.id → Nonempty (X ≃ₗ[Alg] Y) :=
    fun {X Y} _ _ _ _ _ _ g r hrg => by
      let p : Module.End Alg Y := g.comp r
      have hsb : p * (1 - p) = 0 := by
        rw [mul_sub, mul_one, show p * p = p from LinearMap.ext fun y => by
          change g ((r.comp g) (r y)) = g (r y); rw [hrg]; rfl, sub_self]
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show p + (1 - p) = 1 by abel) with
        ⟨v, hv⟩ | ⟨v, hv⟩
      · have h1p := congrArg (v.inv * ·) hsb
        rw [mul_zero, ← mul_assoc, ← hv, v.inv_val, one_mul] at h1p
        have hp1 : p = 1 := hv.symm.trans (sub_eq_zero.mp h1p).symm
        exact ⟨{ toFun := g, invFun := r, map_add' := g.map_add, map_smul' := g.map_smul
                 left_inv := LinearMap.congr_fun hrg
                 right_inv := fun y => LinearMap.congr_fun hp1 y }⟩
      · exfalso; have hp0 := congrArg (· * v.inv) hsb
        rw [zero_mul, mul_assoc, ← hv, v.val_inv, mul_one] at hp0
        have hx0 : ∀ x : X, x = 0 := fun x => by
          have hrgx : r (g x) = x := LinearMap.congr_fun hrg x
          have h2 : r (g (r (g x))) = r 0 := congrArg r (LinearMap.congr_fun hp0 (g x))
          rw [hrgx, hrgx, map_zero] at h2; exact h2
        exact one_ne_zero (α := Module.End Alg X) (LinearMap.ext hx0)
  let obj : Fin e ⊕ (Fin e × Fin h) → Type u := btTubeObj K T
  let instAG := btTubeAG K T; let instMK := btTubeMK K T
  let instMA := btTubeMA K T; let instTw := btTubeTw K T; let instFD := btTubeFD K T
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  let _ : ∀ (i : Fin e) (l : Fin h), Module Alg (btStrSpace K (btW T i l)) :=
    fun i l => btStrModInst K T _ (hw_val i l)
  let _ : ∀ (i : Fin e) (l : Fin h), IsScalarTower K Alg (btStrSpace K (btW T i l)) :=
    fun i l => btStrMod_tower K T _ (hw_val i l)
  have hobj_loc : ∀ x, IsSplitLocalAlg K (Module.End Alg (obj x)) := by
    rintro (j | u)
    · exact hP_loc j
    · exact (btStr_splitLocal_noniso K T).1 _ (hw_val u.1 u.2)
  have hobj_ni : ∀ x y, Nonempty (obj x ≃ₗ[Alg] obj y) → x = y := by
    rintro (i | u) (j | v) ⟨iso⟩
    · exact congrArg Sum.inl (hP_ni i j ⟨iso⟩)
    · exfalso
      let eP : btProj K T i := ⟨btE K T i, (mem_leftProjIdeal_of_idem (hidem i) _).mpr (hidem i)⟩
      have h1 := iso.map_smul (btSoc K T i) eP
      rw [hsoc_kill _ (hw_val v.1 v.2) i (iso eP)] at h1
      have h2 : (btSoc K T i • eP).1 = btSoc K T i :=
        (btBVec_mul_e K T (Sum.inr (Sum.inr i)) i).1 rfl
      exact hsoc_ne i (h2 ▸ congrArg Subtype.val (iso.injective (h1.trans (map_zero iso).symm)))
    · exfalso
      let eP : btProj K T j := ⟨btE K T j, (mem_leftProjIdeal_of_idem (hidem j) _).mpr (hidem j)⟩
      have h1 := iso.symm.map_smul (btSoc K T j) eP
      rw [hsoc_kill _ (hw_val u.1 u.2) j (iso.symm eP)] at h1
      have h2 : (btSoc K T j • eP).1 = btSoc K T j :=
        (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl
      exact hsoc_ne j (h2 ▸ congrArg Subtype.val
        (iso.symm.injective (h1.trans (map_zero iso.symm).symm)))
    · exact congrArg Sum.inr (hw_inj u v
        ((btStr_splitLocal_noniso K T).2.1 _ _ (hw_val u.1 u.2) (hw_val v.1 v.2) ⟨iso⟩))
  have hrad_inj : ∀ j₁ j₂ : Fin e, btRadP T (btD0s T j₁) = btRadP T (btD0s T j₂) → j₁ = j₂ :=
    fun j₁ j₂ h => by
      have h0 : T.nextDart (btPrev T (btD0s T j₁)) = T.nextDart (btPrev T (btD0s T j₂)) :=
        congrArg (fun p : BTStr T => T.nextDart p.1) h
      rw [btNext_prev, btNext_prev] at h0; exact hd0_inj h0
  have hpMid_ex : ∃ pMid : Fin e × Fin h → Option (Fin e),
      ∀ u j, pMid u = some j ↔ btW T u.1 u.2 = btRadP T (btD0s T j) :=
    ⟨fun u => if hp : ∃ j : Fin e, btW T u.1 u.2 = btRadP T (btD0s T j)
        then some hp.choose else none,
     fun u j =>
      ⟨fun h => by
        dsimp only at h; split_ifs at h with hp; injection h with e; exact e ▸ hp.choose_spec,
       fun h => by
        have hex : ∃ j' : Fin e, btW T u.1 u.2 = btRadP T (btD0s T j') := ⟨j, h⟩
        dsimp only; rw [dif_pos hex]
        exact congrArg some (hrad_inj _ _ (by rw [← hex.choose_spec, ← h]))⟩⟩
  rcases hpMid_ex with ⟨pMid, hpMid_iff⟩
  have hRad_v : ∀ j, btValid T (btRadP T (btD0s T j)) := fun j => by
    rcases (hw_radU j).exists with ⟨u, hu⟩; exact hu ▸ hw_val u.1 u.2
  have hTop_v : ∀ j, btValid T (btTopP T (btD0s T j)) := fun j => by
    rcases (hw_radU j).exists with ⟨u, hu⟩; exact (hw_radTop j u hu) ▸ hw_val (sh u.1) u.2
  choose fPj gPj hfPj_inj hgfPj hgPj_surj _ hkgPj using
    fun j => btProjMesh_spec K T j (hRad_v j) (hTop_v j)
  let castStr := @btCastStr K _ T
  have hcast_ap : ∀ {s₁ s₂ : BTStr T} (h₁ : btValid T s₁) (h₂ : btValid T s₂) (he : s₁ = s₂)
      (v : btStrSpace K s₁) (q : Fin (s₂.2.length + 1)),
      castStr h₁ h₂ he v q = v ⟨q.1, by rw [he]; exact q.2⟩ := by rintro s _ _ _ rfl _ _; rfl
  let fR := btTubeFR K T
  let fL := btTubeFL K T
  let fP := btTubeFP K T pMid hpMid_iff hRad_v fPj
  let gP := btTubeGP K T pMid hpMid_iff hTop_v gPj
  let meshNeg (u : Fin e × Fin h) : Bool := !(pMid u).isSome
  have hmesh_all := btMesh_all K T pMid hpMid_iff hRad_v hTop_v
    fPj gPj hfPj_inj hgfPj hgPj_surj
  have hmesh_AR := btMesh_AR K T hobj_loc hobj_ni pMid hpMid_iff hRad_v hTop_v
    fPj gPj hfPj_inj hgfPj hgPj_surj
  have hradProj_all : ∀ j : Fin e, ∃ (u : Fin e × Fin h)
      (π : obj (Sum.inl j) →ₗ[Alg] obj (Sum.inr u)),
      Function.Surjective π ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module Alg Y] [IsScalarTower K Alg Y]
        [FiniteDimensional K Y] (g : obj (Sum.inl j) →ₗ[Alg] Y),
        (¬ ∃ ret : Y →ₗ[Alg] obj (Sum.inl j), ret.comp g = LinearMap.id) →
        ∃ f : obj (Sum.inr u) →ₗ[Alg] Y, f.comp π = g := fun j => by
    rcases (hw_radU j).exists with ⟨u₀, hu₀⟩
    have hp₀ : pMid u₀ = some j := (hpMid_iff u₀ j).mpr hu₀
    let u : Fin e × Fin h := (sh u₀.1, u₀.2)
    let π : obj (Sum.inl j) →ₗ[Alg] obj (Sum.inr u) := gP u₀ j hp₀
    have hπ_surj : Function.Surjective π := fun z => by
      let z' := (castStr (hTop_v j) (hw_val u.1 u.2) (hw_radTop j u₀ hu₀).symm).symm z
      refine ⟨∑ q, z' q • (hgPj_surj j q).choose, ?_⟩
      change castStr (hTop_v j) (hw_val u.1 u.2) (hw_radTop j u₀ hu₀).symm
        (gPj j (∑ q, z' q • (hgPj_surj j q).choose)) = z
      have hsum_g : gPj j (∑ q, z' q • (hgPj_surj j q).choose) = z' := by
        let _ := btStrModInst K T _ (hTop_v j); let _ := btStrMod_tower K T _ (hTop_v j)
        rw [map_sum]
        trans ∑ q, z' q • (Pi.single q (1 : K) : btStrSpace K (btTopP T (btD0s T j)))
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [← IsScalarTower.algebraMap_smul Alg, (gPj j).map_smul,
            IsScalarTower.algebraMap_smul, (hgPj_surj j q).choose_spec]
        · ext q; simp [Pi.single_apply]
      rw [hsum_g]
      exact (castStr (hTop_v j) (hw_val u.1 u.2) (hw_radTop j u₀ hu₀).symm).apply_symm_apply z
    refine ⟨u, π, hπ_surj, fun Y _ _ _ _ _ g hnr => ?_⟩
    have hgsoc := hP_rad j Y g hnr
    have hker_le : ∀ y : obj (Sum.inl j), π y = 0 → g y = 0 := fun y hy => by
      rcases hkgPj j y ((castStr (hTop_v j) (hw_val u.1 u.2)
        (hw_radTop j u₀ hu₀).symm).injective (hy.trans (map_zero _).symm)) with ⟨c, rfl⟩
      rw [← IsScalarTower.algebraMap_smul Alg, g.map_smul, hgsoc, smul_zero]
    choose sec hsec using hπ_surj
    exact ⟨{
      toFun := fun w => g (sec w)
      map_add' := fun _ _ => sub_eq_zero.mp (by
        rw [← map_add, ← map_sub]; exact hker_le _ (by simp [hsec]))
      map_smul' := fun _ _ => sub_eq_zero.mp (by
        rw [← g.map_smul, ← map_sub]; exact hker_le _ (by simp [hsec])) },
      LinearMap.ext fun _ => sub_eq_zero.mp (by
        dsimp; rw [← map_sub]; exact hker_le _ (by simp [hsec]))⟩
  have hdecomp : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module Alg M]
      [IsScalarTower K Alg M] [FiniteDimensional K M],
      ∃ (N : ℕ) (idx : Fin N → Fin e ⊕ (Fin e × Fin h)),
        Nonempty (M ≃ₗ[Alg] ∀ a : Fin N, obj (idx a)) := fun M _ _ _ _ _ =>
    btTube_decomp he obj instAG instMK instMA instTw instFD hobj_loc hobj_ni
      (fun x => by
        rcases x with j | ⟨i, l⟩
        · rw [(btProj_spec K T).1 j]
          have := (hval.2.1 (btD0s T j).fst).2.2; omega
        · dsimp only [obj]; rw [Module.finrank_pi, Fintype.card_fin]; omega)
      pMid fR fL fP
      (fun i l Y _ _ _ _ _ g hnr => by
        rcases (hmesh_AR i l).2.1 Y g hnr with ⟨αR, αL, αP, hα⟩
        refine ⟨αR, αL, αP, fun x => Eq.trans ?_ (hα x)⟩
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl) hradProj_all
      (fun N _ _ _ _ _ => btTube_projCover K T N)
      M
  have hcdet := btTube_cartan_det K T hobj_loc hobj_ni
    (fun h1 h2 f g hgf => hiso_of_ret h1 h2 f g hgf) pMid hpMid_iff hRad_v hTop_v
    fPj gPj hfPj_inj hgfPj hgPj_surj
  refine ⟨MeshTubeData.toSplitStableTube
    { he := he, hh := hh, obj := obj, instAG := instAG, instModK := instMK,
      instModA := instMA, instTower := instTw, instFD := instFD,
      splitLocal := hobj_loc, noniso := hobj_ni,
      nonzeroHomToProj := (btTube_nzHom_and_faithful K T).1,
      decomp := hdecomp,
      faithful_iff := (btTube_nzHom_and_faithful K T).2,
      cartan_det := hcdet,
      radProj := fun j => by
        rcases hradProj_all j with ⟨u, π, hsurj, hlas⟩
        exact ⟨u, π, hsurj, fun y g hnb => hlas (obj y) g fun ⟨ret, hret⟩ => hnb (by
          have hy := hobj_ni (Sum.inl j) y
            (hiso_of_ret (isSplitLocalAlg_isLocalRing (hobj_loc _))
          (isSplitLocalAlg_isLocalRing (hobj_loc y)) g ret hret)
          subst hy
          have hi : Function.Injective (g.restrictScalars K) :=
            Function.LeftInverse.injective (LinearMap.congr_fun hret)
          exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩)⟩,
      fR := fR, fL := fL, pMid := pMid, fP := fP, gP := gP, meshNeg := meshNeg,
      mesh_surj := fun i l z => by
        rcases (hmesh_all i l).2.1 z with ⟨yR, yL, yP, hy⟩
        refine ⟨yR, yL, yP, Eq.trans ?_ hy⟩
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl,
      mesh_comp := fun i l x => by
        refine Eq.trans ?_ ((hmesh_all i l).2.2.1 x)
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl,
      mesh_exact := fun i l yR yL yP h0 => (hmesh_AR i l).1 yR yL yP (by
        refine Eq.trans ?_ h0
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl),
      mesh_left := fun i l y g hnb => by
        rcases ((hmesh_AR i l).2.1 (obj y) g fun ⟨ret, hret⟩ => hnb (by
          have hy := hobj_ni (Sum.inr (i, l)) y
            (hiso_of_ret (isSplitLocalAlg_isLocalRing (hobj_loc _))
              (isSplitLocalAlg_isLocalRing (hobj_loc y)) g ret hret)
          subst hy
          have hi : Function.Injective (g.restrictScalars K) :=
            Function.LeftInverse.injective (LinearMap.congr_fun hret)
          exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩))
          with ⟨αR, αL, αP, hα⟩
        refine ⟨αR, αL, αP, fun x => Eq.trans ?_ (hα x)⟩
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl,
      mesh_right := fun i l x g hnb => by
        rcases ((hmesh_AR i l).2.2.1 (obj x) g fun ⟨sec, hsec⟩ => hnb (by
          have hx := (hobj_ni (Sum.inr (sh i, l)) x
            (hiso_of_ret (isSplitLocalAlg_isLocalRing (hobj_loc _))
              (isSplitLocalAlg_isLocalRing (hobj_loc x)) sec g hsec)).symm
          subst hx
          have hs : Function.Surjective (g.restrictScalars K) :=
            Function.RightInverse.surjective (LinearMap.congr_fun hsec)
          exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩))
          with ⟨βR, βL, βP, hβ⟩
        refine ⟨βR, βL, βP, fun z => Eq.trans ?_ (hβ z)⟩
        congr 1; split
        · next h1 =>
          split
          · rfl
          · next _ h2 => exact nomatch h1.symm.trans h2
        · next j h1 =>
          split
          · next h2 => exact nomatch h1.symm.trans h2
          · next j' h2 => cases Option.some.inj (h1.symm.trans h2); rfl }
    (fun i l => (hmesh_all i l).1), ⟨fun _ => LinearEquiv.refl Alg _⟩⟩

private noncomputable def brauerSplitStableTube (K : Type u) [Field K] (T : BrauerTree) :
    SplitStableTube K (BrauerTreeAlgebra K T) T.numEdges (T.mult * T.numEdges) :=
  (brauerSplitStableTube_exists K T).choose

/-! ### 7E. Explicit star and line Brauer trees and sharp dimension lower bound -/

private lemma brauerStarAdj_irrefl (e : ℕ) :
    Std.Irrefl fun a b : Fin (e + 1) => (a.1 = 0 ∧ 0 < b.1) ∨ (b.1 = 0 ∧ 0 < a.1) :=
  ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private lemma brauerStarAdj_symm (e : ℕ) :
    Std.Symm fun a b : Fin (e + 1) => (a.1 = 0 ∧ 0 < b.1) ∨ (b.1 = 0 ∧ 0 < a.1) :=
  ⟨fun _ _ h => h.symm⟩

private def brauerStarGraph (e : ℕ) : SimpleGraph (Fin (e + 1)) where
  Adj a b := (a.1 = 0 ∧ 0 < b.1) ∨ (b.1 = 0 ∧ 0 < a.1)
  symm := brauerStarAdj_symm e
  loopless := brauerStarAdj_irrefl e

private lemma brauerStarGraph_isTree (e : ℕ) : (brauerStarGraph e).IsTree := by
  refine ⟨⟨fun a b => ?_⟩, fun v p hp => ?_⟩
  · have h0 : ∀ x : Fin (e + 1), (brauerStarGraph e).Reachable 0 x := fun x =>
      if hx : x.1 = 0 then by rw [show x = 0 from Fin.ext hx]
      else SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Nat.pos_of_ne_zero hx⟩)
    exact (h0 a).symm.trans (h0 b)
  · have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.edges.Nodup := hp.isTrail.edges_nodup
    match p with
    | .nil => simp at hlen
    | .cons h1 (.nil) => simp at hlen
    | .cons (u := u) (v := w) h1 (.cons (v := x) h2 q) =>
      by_cases hw : w.1 = 0
      · match q with
        | .nil => simp at hlen
        | .cons (v := y) h3 r =>
          have hx : 0 < x.1 := by rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
          have hy : y = w := Fin.ext (by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
          subst hy; simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (by simp [Sym2.eq_swap])
      · have hu : u.1 = 0 := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hx : x = u := Fin.ext (by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
        subst hx; simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [Sym2.eq_swap])

private lemma brauerStarGraph_hasEdge {e : ℕ} (he : 0 < e) :
    ∃ v w : Fin (e + 1), (brauerStarGraph e).Adj v w :=
  ⟨0, ⟨1, by omega⟩, Or.inl ⟨rfl, Nat.one_pos⟩⟩

private def brauerStarCyc (e : ℕ) (v : Fin (e + 1)) :
    Equiv.Perm { w : Fin (e + 1) // (brauerStarGraph e).Adj v w } :=
  if hv : v.1 = 0 then
    { toFun := fun ⟨w, hw⟩ =>
        ⟨⟨if w.1 = e then 1 else w.1 + 1, by
            rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega⟩,
          Or.inl ⟨hv, by dsimp only; rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨⟨if w.1 = 1 then e else w.1 - 1, by
            rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega⟩,
          Or.inl ⟨hv, by dsimp only; rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> split_ifs <;> omega⟩⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
        have hpos : 0 < w.1 := by rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        have hle : w.1 ≤ e := by omega
        dsimp; split_ifs <;> omega))
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
        have hpos : 0 < w.1 := by rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        have hle : w.1 ≤ e := by omega
        dsimp; split_ifs <;> omega)) }
  else Equiv.refl _

private lemma brauerStarCyc_trans (e : ℕ) (v : Fin (e + 1))
    (x y : { w : Fin (e + 1) // (brauerStarGraph e).Adj v w }) :
    ∃ k : ℕ, (brauerStarCyc e v ^ k) x = y := by
  by_cases hv : v.1 = 0
  · have hx : 0 < x.1.1 ∧ x.1.1 ≤ e := by rcases x.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hy : 0 < y.1.1 ∧ y.1.1 ≤ e := by rcases y.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hstep : ∀ k : ℕ, ((brauerStarCyc e v ^ k) x).1.1 = (x.1.1 - 1 + k) % e + 1 := by
      intro k; induction k with
      | zero =>
        simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hstep1 : ∀ w : { w : Fin (e + 1) // (brauerStarGraph e).Adj v w },
            (brauerStarCyc e v w).1.1 = if w.1.1 = e then 1 else w.1.1 + 1 := fun w => by
          dsimp only [brauerStarCyc]; rw [dif_pos hv]; rfl
        rw [hstep1, ih]
        by_cases h1 : (x.1.1 - 1 + k) % e + 1 = e
        · rw [if_pos h1, show x.1.1 - 1 + (k + 1) = (x.1.1 - 1 + k) + 1 by omega,
            Nat.add_mod, show 1 % e = if e = 1 then 0 else 1 by
              rcases eq_or_lt_of_le (show 1 ≤ e by omega) with rfl | h2
              · simp
              · rw [if_neg (by omega), Nat.mod_eq_of_lt h2]]
          split_ifs with he1
          · subst he1; simp only [Nat.mod_one, add_zero]
          · rw [show (x.1.1 - 1 + k) % e + 1 = e from h1, Nat.mod_self]
        · have hlt : (x.1.1 - 1 + k) % e + 1 < e := by
            have := Nat.mod_lt (x.1.1 - 1 + k) (show 0 < e by omega); omega
          rw [if_neg h1, show x.1.1 - 1 + (k + 1) = (x.1.1 - 1 + k) + 1 by omega,
            Nat.add_mod ((x.1.1 - 1 + k)), Nat.mod_eq_of_lt (show 1 < e by omega),
            Nat.mod_eq_of_lt hlt]
    refine ⟨(y.1.1 + e - x.1.1) % e, Subtype.ext (Fin.ext ?_)⟩
    rw [hstep, Nat.add_mod_mod, show x.1.1 - 1 + (y.1.1 + e - x.1.1) = (y.1.1 - 1) + e by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨0, Subtype.ext (Fin.ext ?_)⟩
    have hx : x.1.1 = 0 := by rcases x.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hy : y.1.1 = 0 := by rcases y.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    simp [hx, hy]

/-- The star Brauer tree with `e >= 1` edges on `Fin (e + 1)` (central exceptional vertex `0` of
multiplicity `m >= 1` adjacent in cyclic order to leaves `1, ..., e`). -/
private def brauerStar (e m : ℕ) (he : 0 < e) (hm : 0 < m) : BrauerTree where
  V := Fin (e + 1)
  instFintype := inferInstance
  instDecidableEq := inferInstance
  tree := brauerStarGraph e
  instDecidableRel := inferInstanceAs
    (DecidableRel fun a b : Fin (e + 1) => (a.1 = 0 ∧ 0 < b.1) ∨ (b.1 = 0 ∧ 0 < a.1))
  isTree := brauerStarGraph_isTree e
  hasEdge := brauerStarGraph_hasEdge he
  cyc := brauerStarCyc e
  cyc_transitive := brauerStarCyc_trans e
  vStar := 0
  mult := m
  mult_pos := hm

private lemma brauerStar_spec (K : Type u) [Field K] {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    (brauerStar e m he hm).numEdges = e ∧
    (brauerStar e m he hm).mult = m ∧
    Module.finrank K (BrauerTreeAlgebra K (brauerStar e m he hm)) = m * e ^ 2 + e := by
  let T := brauerStar e m he hm
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hec : T.numEdges = e := by
    change Fintype.card T.Edge = e; rw [← Fintype.card_fin e]; symm
    refine Fintype.card_congr
      { toFun := fun i => ⟨s((0 : Fin (e + 1)), i.succ), Or.inl ⟨rfl, Nat.succ_pos i.1⟩⟩
        invFun := fun ed =>
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          if ha : ed.1.out.1.1 = 0 then
            ⟨ed.1.out.2.1 - 1, by have := ed.1.out.2.2; rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
          else
            ⟨ed.1.out.1.1 - 1, by have := ed.1.out.1.2; rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
        left_inv := fun i => Fin.ext (by
          let z : Sym2 (Fin (e + 1)) := s(0, i.succ)
          have ho : (z.out.1 = 0 ∧ z.out.2 = i.succ) ∨ (z.out.1 = i.succ ∧ z.out.2 = 0) :=
            Sym2.eq_iff.mp (show s(z.out.1, z.out.2) = s(0, i.succ) from Quot.out_eq z)
          dsimp only; split_ifs with ha <;> dsimp only
          · rcases ho with ⟨_, h2⟩ | ⟨h1, _⟩
            · change z.out.2.1 - 1 = i.1; simp [h2]
            · change z.out.1.1 = 0 at ha; simp [h1] at ha
          · rcases ho with ⟨h1, _⟩ | ⟨h1, _⟩
            · change ¬ z.out.1.1 = 0 at ha; simp [h1] at ha
            · change z.out.1.1 - 1 = i.1; simp [h1])
        right_inv := fun ed => Subtype.ext (by
          dsimp only
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          rcases hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [dif_pos ha, show (⟨ed.1.out.2.1 - 1, _⟩ : Fin e).succ = ed.1.out.2 from
              Fin.ext (by dsimp; omega), ← show ed.1.out.1 = (0 : Fin (e + 1)) from
                 Fin.ext ha, hout]
          · rw [dif_neg (by omega : ¬ ed.1.out.1.1 = 0),
              show (⟨ed.1.out.1.1 - 1, _⟩ : Fin e).succ = ed.1.out.1 from
                Fin.ext (by dsimp; omega),
              ← show ed.1.out.2 = (0 : Fin (e + 1)) from Fin.ext hb, Sym2.eq_swap, hout]) }
  have hd0 : T.degree (0 : Fin (e + 1)) = e :=
    (@Fintype.card_congr (Fin e) { w : T.V // T.tree.Adj (0 : Fin (e + 1)) w }
      inferInstance (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)
      { toFun := fun i => ⟨i.succ, Or.inl ⟨rfl, Nat.succ_pos _⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨w.1 - 1, by rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
          rcases hw with ⟨_, h⟩ | ⟨_, h⟩
          · dsimp; omega
          · exact absurd h (Nat.lt_irrefl 0))) }).symm.trans (Fintype.card_fin e)
  have hds : ∀ i : Fin e, T.degree i.succ = 1 := fun i =>
    (@Fintype.card_eq_one_iff { w : T.V // T.tree.Adj i.succ w }
      (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)).mpr
      ⟨⟨(0 : Fin (e + 1)), Or.inr ⟨rfl, Nat.succ_pos _⟩⟩, fun ⟨w, hw⟩ =>
        Subtype.ext (Fin.ext (by
            rcases hw with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h (Nat.succ_ne_zero i.1)
            · exact h))⟩
  refine ⟨hec, rfl, (btFinrank K T).2.trans ?_⟩
  change (∑ v : Fin (e + 1), T.vertexMult v * T.degree v ^ 2) = m * e ^ 2 + e
  rw [Fin.sum_univ_succ, hd0]
  have hv0 : T.vertexMult (0 : Fin (e + 1)) = m := by
    dsimp only [BrauerTree.vertexMult]; exact if_pos rfl
  have hvs : ∀ x : Fin e, T.vertexMult x.succ = 1 := fun x => by
    dsimp only [BrauerTree.vertexMult]; exact if_neg (Fin.succ_ne_zero x)
  simp only [hv0, hvs, hds, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma brauerStarAlgEquiv_nonempty (K : Type u) [Field K] {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) :
    Nonempty (BrauerTreeAlgebra K (brauerStar e m he hm) ≃ₐ[K]
      CyclicNakayamaAlgebra K e (m * e + 1)) := by
  let T := brauerStar e m he hm
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let L := m * e + 1
  let B := BrauerTreeAlgebra K T
  let N := CyclicNakayamaAlgebra K e L
  let mkB := RingQuot.mkAlgHom K (BrauerTreeRel K T)
  let mkN := RingQuot.mkAlgHom K (CyclicNakayamaRel K e L)
  let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
  let edOf : Fin e → T.Edge :=
    fun i => ⟨s((0 : Fin (e + 1)), i.succ), Or.inl ⟨rfl, Nat.succ_pos i.1⟩⟩
  let idxOf : T.Edge → Fin e := fun ed =>
    have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
    have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
      (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
    if ha : ed.1.out.1.1 = 0 then
      ⟨ed.1.out.2.1 - 1, by rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
    else ⟨ed.1.out.1.1 - 1, by rcases hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩
  have hidx_ed : ∀ i : Fin e, idxOf (edOf i) = i := fun i => Fin.ext (by
    let z : Sym2 (Fin (e + 1)) := s(0, i.succ)
    have ho : (z.out.1 = 0 ∧ z.out.2 = i.succ) ∨ (z.out.1 = i.succ ∧ z.out.2 = 0) :=
      Sym2.eq_iff.mp (show s(z.out.1, z.out.2) = s(0, i.succ) from Quot.out_eq z)
    dsimp only [idxOf, edOf]; split_ifs with ha <;> dsimp only
    · rcases ho with ⟨_, h2⟩ | ⟨h1, _⟩
      · change z.out.2.1 - 1 = i.1; simp [h2]
      · change z.out.1.1 = 0 at ha; simp [h1] at ha
    · rcases ho with ⟨h1, _⟩ | ⟨h1, _⟩
      · change ¬ z.out.1.1 = 0 at ha; simp [h1] at ha
      · change z.out.1.1 - 1 = i.1; simp [h1])
  have hed_idx : ∀ ed : T.Edge, edOf (idxOf ed) = ed := fun ed => Subtype.ext (by
    dsimp only [idxOf, edOf]
    have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
    have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
      (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
    by_cases ha : ed.1.out.1.1 = 0
    · rw [dif_pos ha]
      have hb : 0 < ed.1.out.2.1 := by rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      rw [show (⟨ed.1.out.2.1 - 1, _⟩ : Fin e).succ = ed.1.out.2 from Fin.ext (by dsimp; omega),
        show (0 : Fin (e + 1)) = ed.1.out.1 from Fin.ext ha.symm, hout]
    · rw [dif_neg ha]
      rcases hadj with ⟨h, _⟩ | ⟨hb, _⟩
      · exact absurd h ha
      · rw [show (⟨ed.1.out.1.1 - 1, _⟩ : Fin e).succ = ed.1.out.1 from Fin.ext (by dsimp; omega),
          show (0 : Fin (e + 1)) = ed.1.out.2 from Fin.ext hb.symm, Sym2.eq_swap, hout])
  let cDart : Fin e → T.tree.Dart :=
    fun i => ⟨((0 : Fin (e + 1)), i.succ), Or.inl ⟨rfl, Nat.succ_pos i.1⟩⟩
  have hcDart_next : ∀ i : Fin e, T.nextDart (cDart i) = cDart (sh i) := fun i => by
    apply SimpleGraph.Dart.ext; refine Prod.ext rfl (Fin.ext ?_)
    change (if i.1 + 1 = e then 1 else i.1 + 1 + 1) = (i.1 + 1) % e + 1
    by_cases h1 : i.1 + 1 = e
    · rw [if_pos h1, h1, Nat.mod_self]
    · rw [if_neg h1, Nat.mod_eq_of_lt (by omega)]
  have hcDart_it : ∀ (k : ℕ) (i : Fin e),
      (T.nextDart)^[k] (cDart i) = cDart ⟨(i.1 + k) % e, Nat.mod_lt _ he⟩ := fun k => by
    induction k with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      intro i; rw [Function.iterate_succ_apply, hcDart_next, ih]
      exact congrArg cDart (Fin.ext (by
        dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc, add_comm 1 k]))
  have hlDart_next : ∀ i : Fin e, T.nextDart (cDart i).symm = (cDart i).symm := fun i => by
    apply SimpleGraph.Dart.ext; refine Prod.ext rfl (Fin.ext ?_)
    have hnz : ¬ (i.succ : Fin (e + 1)).1 = 0 := Nat.succ_ne_zero i.1
    change (brauerStarCyc e i.succ ⟨(0 : Fin (e + 1)), Or.inr ⟨rfl, Nat.succ_pos i.1⟩⟩).1.1 = 0
    dsimp only [brauerStarCyc]; rw [dif_neg hnz]; rfl
  have hdart_cases : ∀ d : T.tree.Dart,
      (d.fst.1 = 0 ∧ d = cDart (idxOf ⟨d.edge, d.edge_mem⟩)) ∨
      (d.fst.1 ≠ 0 ∧ d = (cDart (idxOf ⟨d.edge, d.edge_mem⟩)).symm) := fun d => by
    have hd := d.adj
    by_cases h0 : d.fst.1 = 0
    · left; refine ⟨h0, ?_⟩
      have hs : 0 < d.snd.1 := by rcases hd with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      let i : Fin e := ⟨d.snd.1 - 1, by omega⟩
      have hde : d = cDart i := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext (Fin.ext h0) (Fin.ext (by dsimp [cDart, i]; omega))
      have hed : (⟨d.edge, d.edge_mem⟩ : T.Edge) = edOf i := Subtype.ext (by rw [hde]; rfl)
      rw [hed, hidx_ed, hde]
    · right; refine ⟨h0, ?_⟩
      rcases hd with ⟨h, _⟩ | ⟨hs0, hfp⟩
      · exact absurd h h0
      · let i : Fin e := ⟨d.fst.1 - 1, by omega⟩
        have hde : d = (cDart i).symm := by
          apply SimpleGraph.Dart.ext
          exact Prod.ext (Fin.ext (by change d.fst.1 = i.1 + 1; dsimp [i]; omega)) (Fin.ext hs0)
        have hed : (⟨d.edge, d.edge_mem⟩ : T.Edge) = edOf i :=
          Subtype.ext (by rw [hde]; exact Sym2.eq_swap)
        rw [hed, hidx_ed, hde]
  have hval0 : T.valency (0 : Fin (e + 1)) = m * e := by
    have hd0 : T.degree (0 : Fin (e + 1)) = e :=
      (@Fintype.card_congr (Fin e) { w : T.V // T.tree.Adj (0 : Fin (e + 1)) w }
        inferInstance (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)
        { toFun := fun i => ⟨i.succ, Or.inl ⟨rfl, Nat.succ_pos _⟩⟩
          invFun := fun ⟨w, hw⟩ => ⟨w.1 - 1, by rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
          left_inv := fun _ => Fin.ext (by simp)
          right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
            rcases hw with ⟨_, h⟩ | ⟨_, h⟩
            · dsimp; omega
            · exact absurd h (Nat.lt_irrefl 0))) }).symm.trans (Fintype.card_fin e)
    have hv0 : T.vertexMult (0 : Fin (e + 1)) = m := by
      dsimp only [BrauerTree.vertexMult]; exact if_pos rfl
    change T.vertexMult (0 : Fin (e + 1)) * T.degree (0 : Fin (e + 1)) = m * e
    rw [hv0, hd0]
  have hvals : ∀ i : Fin e, T.valency i.succ = 1 := fun i => by
    have hds : T.degree i.succ = 1 :=
      (@Fintype.card_eq_one_iff { w : T.V // T.tree.Adj i.succ w }
        (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)).mpr
        ⟨⟨(0 : Fin (e + 1)), Or.inr ⟨rfl, Nat.succ_pos _⟩⟩, fun ⟨w, hw⟩ =>
          Subtype.ext (Fin.ext (by
            rcases hw with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h (Nat.succ_ne_zero i.1)
            · exact h))⟩
    have hvs : T.vertexMult i.succ = 1 := by
      dsimp only [BrauerTree.vertexMult]; exact if_neg (Fin.succ_ne_zero i)
    change T.vertexMult i.succ * T.degree i.succ = 1
    rw [hvs, hds]
  -- Forward homomorphism `fwd : B →ₐ[K] N`:
  rcases nakAlgebra_rels K (L := L) he with
    ⟨hr_id, hr_or, hr_sum, hr_src, hr_tgt, hr_nil, hr_p0, hr_ps⟩
  have hpm := nakPath_mul (K := K) (L := L) he
  have hnil : ∀ k j, L ≤ k → nakPath K e L k j = 0 := fun k j hk => by
    obtain ⟨c, rfl⟩ : ∃ c, k = c + L := ⟨k - L, by omega⟩
    have h0 := hpm c L j (nakShift he j c)
    rw [if_pos rfl, hr_nil, mul_zero] at h0; exact h0.symm
  have hsrc_p : ∀ k (i j : Fin e),
      nakIdem K e L i * nakPath K e L k j = if i = j then nakPath K e L k j else 0 :=
    fun k i j => by
      rw [← hr_p0 i, hpm, zero_add,
        show nakShift he i 0 = i from Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2])]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
  have htgt_p : ∀ k (i j : Fin e),
      nakPath K e L k i * nakIdem K e L j =
        if j = nakShift he i k then nakPath K e L k i else 0 :=
    fun k i j => by rw [← hr_p0 j, hpm, add_zero]
  let fwd0 : FreeAlgebra K (T.Edge ⊕ T.tree.Dart) →ₐ[K] N :=
    FreeAlgebra.lift K (Sum.elim
      (fun ed => nakIdem K e L (idxOf ed))
      (fun d => if d.fst.1 = 0 then nakArr K e L (idxOf ⟨d.edge, d.edge_mem⟩)
                else nakPath K e L (m * e) (idxOf ⟨d.edge, d.edge_mem⟩)))
  have hfwd_c : ∀ (k : ℕ) (i : Fin e),
      fwd0 (brauerCyclePath K T k (cDart i)) = nakPath K e L k i := fun k => by
    induction k with
    | zero =>
      intro i; simp only [fwd0, brauerCyclePath, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      change nakIdem K e L (idxOf (edOf i)) = nakPath K e L 0 i; rw [hidx_ed]; rfl
    | succ k ih =>
      intro i; rw [brauerCyclePath, map_mul, hcDart_next, ih]
      simp only [fwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      change (if (0 : ℕ) = 0 then nakArr K e L (idxOf (edOf i)) else _) * _ = _
      rw [if_pos rfl, hidx_ed, hr_ps]; rfl
  have hfwd_rel : ∀ {x y}, BrauerTreeRel K T x y → fwd0 x = fwd0 y := by
    intro x y hr; cases hr with
    | idem ed =>
      simp only [fwd0, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]; exact hr_id _
    | orth e₁ e₂ hne =>
      simp only [fwd0, map_mul, map_zero, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact hr_or _ _ fun h => hne (by rw [← hed_idx e₁, ← hed_idx e₂, h])
    | sum_one =>
      simp only [fwd0, map_sum, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      have heq := (Equiv.ofBijective edOf ⟨fun a b h => by
          have := congrArg idxOf h; rwa [hidx_ed, hidx_ed] at this,
          fun ed => ⟨idxOf ed, hed_idx ed⟩⟩).sum_comp (fun ed => nakIdem K e L (idxOf ed))
      dsimp only [BrauerTree.allEdges]; rw [← heq]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hr_sum
      change nakIdem K e L (idxOf (edOf i)) = nakIdem K e L i; rw [hidx_ed]
    | arrow_src d =>
      simp only [fwd0, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      split_ifs
      · exact hr_src _
      · exact (hsrc_p _ _ _).trans (if_pos rfl)
    | arrow_tgt d =>
      simp only [fwd0, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      rcases hdart_cases d with ⟨h0, hd⟩ | ⟨h0, hd⟩
      · rw [if_pos h0]
        set i := idxOf ⟨d.edge, d.edge_mem⟩
        have hnx : idxOf ⟨(T.nextDart d).edge, (T.nextDart d).edge_mem⟩ = sh i := by
          rw [hd, hcDart_next]; exact hidx_ed (sh i)
        rw [hnx]; exact hr_tgt i
      · rw [if_neg h0]
        set i := idxOf ⟨d.edge, d.edge_mem⟩
        have hnx : idxOf ⟨(T.nextDart d).edge, (T.nextDart d).edge_mem⟩ = i := by
          rw [hd, hlDart_next]
          have : (⟨(cDart i).symm.edge, (cDart i).symm.edge_mem⟩ : T.Edge) = edOf i :=
            Subtype.ext Sym2.eq_swap
          rw [this]; exact hidx_ed i
        rw [hnx, htgt_p]
        have hsh_me : nakShift he i (m * e) = i :=
          Fin.ext (by dsimp [nakShift]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])
        exact if_pos hsh_me.symm
    | cross_zero d₁ d₂ hne =>
      simp only [fwd0, map_mul, map_zero, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      have ha1 : ∀ j, nakArr K e L j = nakPath K e L 1 j := fun j =>
        (hr_tgt j).symm.trans (by rw [← hr_p0, ← hr_ps])
      rcases hdart_cases d₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases hdart_cases d₂ with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact absurd (Fin.ext (h1.trans h2.symm)) hne
      · rw [if_pos h1, if_neg h2, ha1, hpm]; split_ifs
        · exact hnil _ _ (by dsimp [L]; omega)
        · rfl
      · rw [if_neg h1, if_pos h2, ha1, hpm]; split_ifs
        · exact hnil _ _ (by dsimp [L]; omega)
        · rfl
      · rw [if_neg h1, if_neg h2, hpm]; split_ifs
        · exact hnil _ _ (by have := Nat.mul_pos hm he; dsimp [L]; omega)
        · rfl
    | cycle_eq d =>
      have hl1 : ∀ i : Fin e,
          fwd0 (brauerCyclePath K T (T.valency (cDart i).symm.fst) (cDart i).symm) =
            nakPath K e L (m * e) i := fun i => by
        have hvf : T.valency (cDart i).symm.fst = 1 := hvals i
        have hed : (⟨(cDart i).symm.edge, (cDart i).symm.edge_mem⟩ : T.Edge) = edOf i :=
          Subtype.ext Sym2.eq_swap
        rw [hvf, brauerCyclePath, brauerCyclePath, map_mul, hlDart_next]
        simp only [fwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        change (if i.1 + 1 = 0 then _ else _) * _ = _
        rw [if_neg (Nat.succ_ne_zero i.1), hed, hidx_ed, htgt_p]
        exact if_pos (Fin.ext (by
          dsimp [nakShift]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])).symm
      rcases hdart_cases d with ⟨_, hd⟩ | ⟨_, hd⟩
      · set i := idxOf ⟨d.edge, d.edge_mem⟩
        rw [hd]; change fwd0 (brauerCyclePath K T (T.valency (0 : Fin (e + 1))) (cDart i)) = _
        rw [hval0, hfwd_c, hl1]
      · set i := idxOf ⟨d.edge, d.edge_mem⟩
        rw [hd, SimpleGraph.Dart.symm_symm, hl1]
        change _ = fwd0 (brauerCyclePath K T (T.valency (0 : Fin (e + 1))) (cDart i))
        rw [hval0, hfwd_c]
  let fwd : B →ₐ[K] N := RingQuot.liftAlgHom K ⟨fwd0, fun _ _ h => hfwd_rel h⟩
  -- Inverse homomorphism `bwd : N →ₐ[K] B` (proved directly from `BrauerTreeRel`):
  let bwd0 : FreeAlgebra K (Fin e ⊕ Fin e) →ₐ[K] B :=
    FreeAlgebra.lift K (Sum.elim
      (fun i => mkB (FreeAlgebra.ι K (Sum.inl (edOf i))))
      (fun i => mkB (FreeAlgebra.ι K (Sum.inr (cDart i)))))
  have hbwd_p : ∀ (k : ℕ) (i : Fin e),
      bwd0 (cyclicNakayamaPath K e k i) = mkB (brauerCyclePath K T k (cDart i)) := fun k => by
    induction k with
    | zero => intro i; simp [bwd0, cyclicNakayamaPath, brauerCyclePath]; rfl
    | succ k ih =>
      intro i; rw [cyclicNakayamaPath, map_mul, ih, brauerCyclePath, map_mul, hcDart_next]
      simp [bwd0]; rfl
  have hcyc_split : ∀ (k : ℕ) (i : Fin e),
      mkB (brauerCyclePath K T (k + 1) (cDart i)) =
        mkB (brauerCyclePath K T k (cDart i)) *
          mkB (FreeAlgebra.ι K (Sum.inr ((T.nextDart)^[k] (cDart i)))) := fun k => by
    induction k with
    | zero =>
      intro i; simp only [brauerCyclePath, Function.iterate_zero, id_eq]
      have hs : mkB (FreeAlgebra.ι K (Sum.inl (edOf i))) *
          mkB (FreeAlgebra.ι K (Sum.inr (cDart i))) =
            mkB (FreeAlgebra.ι K (Sum.inr (cDart i))) := by
        rw [← map_mul]; exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_src (K := K) (cDart i))
      have ht : mkB (brauerCyclePath K T 1 (cDart i)) =
          mkB (FreeAlgebra.ι K (Sum.inr (cDart i))) :=
        RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_tgt (K := K) (cDart i))
      exact ht.trans hs.symm
    | succ k ih =>
      intro i; conv_lhs => rw [brauerCyclePath, map_mul]
      rw [hcDart_next, ih, Function.iterate_succ_apply, hcDart_next, ← mul_assoc]
      congr 1; rw [brauerCyclePath, map_mul, hcDart_next]
  have hleaf_eq : ∀ i : Fin e,
      mkB (brauerCyclePath K T (m * e) (cDart i)) =
        mkB (FreeAlgebra.ι K (Sum.inr (cDart i).symm)) := fun i => by
    have h1 : mkB (brauerCyclePath K T (T.valency (0 : Fin (e + 1))) (cDart i)) =
        mkB (brauerCyclePath K T (T.valency i.succ) (cDart i).symm) :=
      RingQuot.mkAlgHom_rel K (BrauerTreeRel.cycle_eq (K := K) (cDart i))
    rw [hval0, hvals i, brauerCyclePath, brauerCyclePath] at h1
    exact h1.trans (RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_tgt (K := K) (cDart i).symm))
  have hbwd_rel : ∀ {x y}, CyclicNakayamaRel K e L x y → bwd0 x = bwd0 y := by
    intro x y hr; cases hr with
    | idem i =>
      rw [map_mul]; simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl]; rw [← map_mul]
      exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.idem (K := K) (edOf i))
    | orth i j hne =>
      rw [map_mul, map_zero]; simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      rw [← map_mul, ← map_zero mkB]
      exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.orth (K := K) (edOf i) (edOf j) fun h =>
        hne (by have := congrArg idxOf h; rwa [hidx_ed, hidx_ed] at this))
    | sum_one =>
      rw [map_sum, map_one]
      have h1 : (∑ i : Fin e, bwd0 (FreeAlgebra.ι K (Sum.inl i))) =
          mkB (∑ i : Fin e, FreeAlgebra.ι K (Sum.inl (edOf i) : T.Edge ⊕ T.tree.Dart)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => FreeAlgebra.lift_ι_apply _ _
      have heq := (Equiv.ofBijective edOf ⟨fun a b h => by
          have := congrArg idxOf h; rwa [hidx_ed, hidx_ed] at this,
          fun ed => ⟨idxOf ed, hed_idx ed⟩⟩).sum_comp
        (fun ed : T.Edge => FreeAlgebra.ι K (Sum.inl ed : T.Edge ⊕ T.tree.Dart))
      rw [h1, show (∑ i : Fin e, FreeAlgebra.ι K (Sum.inl (edOf i) : T.Edge ⊕ T.tree.Dart)) =
        ∑ ed ∈ T.allEdges, FreeAlgebra.ι K (Sum.inl ed) from heq, ← map_one mkB]
      exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.sum_one (K := K))
    | arrow_src i =>
      rw [map_mul]; simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      rw [← map_mul]
      exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_src (K := K) (cDart i))
    | arrow_tgt i _ =>
      rw [map_mul]; simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      rw [← map_mul]
      have ht : mkB (FreeAlgebra.ι K (Sum.inr (cDart i)) *
          FreeAlgebra.ι K (Sum.inl ⟨(T.nextDart (cDart i)).edge,
            (T.nextDart (cDart i)).edge_mem⟩)) =
          mkB (FreeAlgebra.ι K (Sum.inr (cDart i))) :=
        RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_tgt (K := K) (cDart i))
      rw [hcDart_next] at ht; exact ht
    | nilp i =>
      rw [map_zero, hbwd_p, show L = m * e + 1 from rfl, hcyc_split, hleaf_eq, hcDart_it,
        show (⟨(i.1 + m * e) % e, Nat.mod_lt _ he⟩ : Fin e) = i from
          Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]),
        ← map_mul, ← map_zero mkB]
      exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.cross_zero (K := K) (cDart i).symm (cDart i)
        (Fin.succ_ne_zero i))
  let bwd : N →ₐ[K] B := RingQuot.liftAlgHom K ⟨bwd0, fun _ _ h => hbwd_rel h⟩
  have hbf : bwd.comp fwd = AlgHom.id K B := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; ext x; rcases x with ed | d
    · change bwd (fwd (mkB (FreeAlgebra.ι K (Sum.inl ed)))) = mkB (FreeAlgebra.ι K (Sum.inl ed))
      have h1 : fwd (mkB (FreeAlgebra.ι K (Sum.inl ed))) = nakIdem K e L (idxOf ed) := by
        dsimp only [fwd, mkB]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ _
      rw [h1]; dsimp only [bwd, nakIdem]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hed_idx]
    · change bwd (fwd (mkB (FreeAlgebra.ι K (Sum.inr d)))) = mkB (FreeAlgebra.ι K (Sum.inr d))
      have h1 : fwd (mkB (FreeAlgebra.ι K (Sum.inr d))) =
          if d.fst.1 = 0 then nakArr K e L (idxOf ⟨d.edge, d.edge_mem⟩)
          else nakPath K e L (m * e) (idxOf ⟨d.edge, d.edge_mem⟩) := by
        dsimp only [fwd, mkB]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ _
      rw [h1]
      rcases hdart_cases d with ⟨h0, hd⟩ | ⟨h0, hd⟩
      · rw [if_pos h0]; dsimp only [bwd, nakArr]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        simp only [bwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        exact congrArg (fun z => mkB (FreeAlgebra.ι K (Sum.inr z))) hd.symm
      · rw [if_neg h0]; dsimp only [bwd, nakPath]; rw [RingQuot.liftAlgHom_mkAlgHom_apply,
          hbwd_p, hleaf_eq]
        exact congrArg (fun z => mkB (FreeAlgebra.ι K (Sum.inr z))) hd.symm
  have hfb : fwd.comp bwd = AlgHom.id K N := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; ext x; rcases x with i | i
    · change fwd (bwd (nakIdem K e L i)) = nakIdem K e L i
      have h1 : bwd (nakIdem K e L i) = mkB (FreeAlgebra.ι K (Sum.inl (edOf i))) := by
        dsimp only [bwd, nakIdem]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ _
      rw [h1]; dsimp only [fwd, mkB]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      simp only [fwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inl, hidx_ed]
    · change fwd (bwd (nakArr K e L i)) = nakArr K e L i
      have h1 : bwd (nakArr K e L i) = mkB (FreeAlgebra.ι K (Sum.inr (cDart i))) := by
        dsimp only [bwd, nakArr]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ _
      rw [h1]; dsimp only [fwd, mkB]; rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      simp only [fwd0, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      change (if (0 : ℕ) = 0 then nakArr K e L (idxOf (edOf i)) else _) = _
      rw [if_pos rfl, hidx_ed]
  exact ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf⟩

private lemma brauerLineAdj_irrefl (e : ℕ) :
    Std.Irrefl fun a b : Fin (e + 1) => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
  ⟨fun _ h => by omega⟩

private lemma brauerLineAdj_symm (e : ℕ) :
    Std.Symm fun a b : Fin (e + 1) => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
  ⟨fun _ _ h => h.symm⟩

private def brauerLineGraph (e : ℕ) : SimpleGraph (Fin (e + 1)) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := brauerLineAdj_symm e
  loopless := brauerLineAdj_irrefl e

private lemma brauerLineGraph_isTree (e : ℕ) : (brauerLineGraph e).IsTree := by
  refine ⟨⟨fun a b => ?_⟩, fun v p hp => ?_⟩
  · have h0 : ∀ (k : ℕ) (hk : k < e + 1), (brauerLineGraph e).Reachable 0 ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        intro hk; exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
    exact (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
  · have hlen : 3 ≤ p.length := hp.three_le_length
    have hne : p.support.tail ≠ [] := by
      cases p with | nil => simp at hlen | cons _ _ => simp
    have hex : ∃ w ∈ p.support.tail, ∀ z ∈ p.support.tail, z.1 ≤ w.1 := by
      have : ∀ l : List (Fin (e + 1)), l ≠ [] → ∃ w ∈ l, ∀ z ∈ l, z.1 ≤ w.1 := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _; rcases t with _ | ⟨b, t'⟩
          · exact ⟨a, List.mem_singleton_self a, fun z hz => by
                simp only [List.mem_singleton] at hz; subst hz; exact le_rfl⟩
          · rcases ih (List.cons_ne_nil b t') with ⟨w, hw, hmax⟩
            exact if haw : w.1 ≤ a.1 then
              ⟨a, List.mem_cons_self, fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact le_rfl
                · exact (hmax z hz').trans haw⟩
            else ⟨w, List.mem_cons_of_mem a hw, fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · omega
              · exact hmax z hz'⟩
      exact this _ hne
    rcases hex with ⟨w, hw, hmax⟩
    have hsup : ∀ z ∈ p.support, z.1 ≤ w.1 := fun z hz => by
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hmax z q.end_mem_support
        · exact hmax z hz'
    -- Simpler direct check: split `p` at `w` using `takeUntil` and `dropUntil`.
    have hwm : w ∈ p.support := List.mem_of_mem_tail hw
    by_cases hvw : w = v
    · subst hvw
      cases p with
      | nil => simp at hlen
      | @cons _ x _ h1 q =>
        have hnd : (s(w, x) :: q.edges).Nodup := hp.isTrail.edges_nodup
        have hqr : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
        cases hrev : q.reverse with
        | nil =>
          have hl0 : q.length = 0 := by rw [← SimpleGraph.Walk.length_reverse, hrev]; rfl
          simp [hl0] at hlen
        | @cons _ y _ h2 r =>
          have hxw : x.1 + 1 = w.1 := by
            have := hsup x (List.mem_cons_of_mem w q.start_mem_support)
            rcases h1 with h | h <;> omega
          have hyw : y.1 + 1 = w.1 := by
            have hym : y ∈ q.support := by
              rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hrev]
              exact List.mem_cons_of_mem w r.start_mem_support
            have := hsup y (List.mem_cons_of_mem w hym)
            rcases h2 with h | h <;> omega
          have hxy : y = x := Fin.ext (by omega)
          subst hxy
          have hmem : s(w, y) ∈ q.edges := by
            rw [← List.mem_reverse, ← hqr, hrev]; exact List.mem_cons_self
          exact (List.nodup_cons.mp hnd).1 hmem
    · let q1 := p.takeUntil w hwm
      let q2 := p.dropUntil w hwm
      have hsp : q1.append q2 = p := SimpleGraph.Walk.take_spec p hwm
      have hed : q1.edges ++ q2.edges = p.edges := by
        rw [← SimpleGraph.Walk.edges_append, hsp]
      have hnd : (q1.edges ++ q2.edges).Nodup := hed ▸ hp.isTrail.edges_nodup
      cases hr1 : q1.reverse with
      | nil => exact hvw (SimpleGraph.Walk.eq_of_length_eq_zero (by
          rw [← SimpleGraph.Walk.length_reverse, hr1]; rfl)).symm
      | @cons _ x _ h1 r1 =>
        cases hq2 : q2 with
        | nil => exact hvw rfl
        | @cons _ y _ h2 r2 =>
          have hxm : x ∈ p.support := by
            rw [← hsp, SimpleGraph.Walk.support_append]; refine List.mem_append_left _ ?_
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr1]
            exact List.mem_cons_of_mem w r1.start_mem_support
          have hym : y ∈ p.support := by
            rw [← hsp, SimpleGraph.Walk.support_append]; refine List.mem_append_right _ ?_
            rw [hq2]; simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact r2.start_mem_support
          have hxw : x.1 + 1 = w.1 := by have := hsup x hxm; rcases h1 with h | h <;> omega
          have hyw : y.1 + 1 = w.1 := by have := hsup y hym; rcases h2 with h | h <;> omega
          have hxy : x = y := Fin.ext (by omega)
          subst hxy
          have hm1 : s(w, x) ∈ q1.edges := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse, hr1]
            exact List.mem_cons_self
          have hm2 : s(w, x) ∈ q2.edges := by rw [hq2]; exact List.mem_cons_self
          exact (List.nodup_append.mp hnd).2.2 _ hm1 _ hm2 rfl

private lemma brauerLineGraph_hasEdge {e : ℕ} (he : 0 < e) :
    ∃ v w : Fin (e + 1), (brauerLineGraph e).Adj v w :=
  ⟨0, ⟨1, by omega⟩, Or.inl rfl⟩

private def brauerLineCyc (e : ℕ) (v : Fin (e + 1)) :
    Equiv.Perm { w : Fin (e + 1) // (brauerLineGraph e).Adj v w } :=
  if hv : 0 < v.1 ∧ v.1 < e then
    { toFun := fun ⟨w, _⟩ =>
        ⟨⟨if w.1 < v.1 then v.1 + 1 else v.1 - 1, by split_ifs <;> omega⟩,
          by dsimp [brauerLineGraph]; split_ifs <;> omega⟩
      invFun := fun ⟨w, _⟩ =>
        ⟨⟨if w.1 < v.1 then v.1 + 1 else v.1 - 1, by split_ifs <;> omega⟩,
          by dsimp [brauerLineGraph]; split_ifs <;> omega⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
        rcases hw with h | h <;> (dsimp; split_ifs <;> omega)))
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
        rcases hw with h | h <;> (dsimp; split_ifs <;> omega))) }
  else Equiv.refl _

private lemma brauerLineCyc_trans (e : ℕ) (v : Fin (e + 1))
    (x y : { w : Fin (e + 1) // (brauerLineGraph e).Adj v w }) :
    ∃ k : ℕ, (brauerLineCyc e v ^ k) x = y := by
  by_cases hxy : x = y
  · exact ⟨0, by simp [hxy]⟩
  · by_cases hv : 0 < v.1 ∧ v.1 < e
    · refine ⟨1, Subtype.ext (Fin.ext ?_)⟩
      rw [pow_one]; dsimp [brauerLineCyc]; rw [dif_pos hv]
      have hne : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Fin.ext h))
      change (if x.1.1 < v.1 then v.1 + 1 else v.1 - 1) = y.1.1
      rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;> (split_ifs <;> omega)
    · exfalso; apply hxy; apply Subtype.ext; apply Fin.ext
      have := v.2; rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;> omega

/-- The linear (path) Brauer tree with `e >= 1` edges on `Fin (e + 1)` (`0 - 1 - ... - e`, with
exceptional end-leaf `0` of multiplicity `m >= 1`). -/
private def brauerLine (e m : ℕ) (he : 0 < e) (hm : 0 < m) : BrauerTree where
  V := Fin (e + 1)
  instFintype := inferInstance
  instDecidableEq := inferInstance
  tree := brauerLineGraph e
  instDecidableRel := inferInstanceAs
    (DecidableRel fun a b : Fin (e + 1) => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)
  isTree := brauerLineGraph_isTree e
  hasEdge := brauerLineGraph_hasEdge he
  cyc := brauerLineCyc e
  cyc_transitive := brauerLineCyc_trans e
  vStar := 0
  mult := m
  mult_pos := hm

private lemma brauerLine_spec (K : Type u) [Field K] {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    (brauerLine e m he hm).numEdges = e ∧
    (brauerLine e m he hm).mult = m ∧
    Module.finrank K (BrauerTreeAlgebra K (brauerLine e m he hm)) =
      if e = 1 then m + 1 else m + 4 * e - 3 := by
  let T := brauerLine e m he hm
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hec : T.numEdges = e := by
    change Fintype.card T.Edge = e; rw [← Fintype.card_fin e]; symm
    refine Fintype.card_congr
      { toFun := fun i => ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), Or.inl rfl⟩
        invFun := fun ed => ⟨min ed.1.out.1.1 ed.1.out.2.1, by
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerLineGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerLineGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          have := ed.1.out.1.2; have := ed.1.out.2.2
          rcases hadj with h | h <;> omega⟩
        left_inv := fun i => Fin.ext (by
          let a : Fin (e + 1) := ⟨i.1, by omega⟩
          let b : Fin (e + 1) := ⟨i.1 + 1, by omega⟩
          let z : Sym2 (Fin (e + 1)) := s(a, b)
          have ho : (z.out.1 = a ∧ z.out.2 = b) ∨ (z.out.1 = b ∧ z.out.2 = a) :=
            Sym2.eq_iff.mp (show s(z.out.1, z.out.2) = s(a, b) from Quot.out_eq z)
          change min z.out.1.1 z.out.2.1 = i.1
          rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> dsimp [a, b] <;> omega)
        right_inv := fun ed => Subtype.ext (by
          dsimp only
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerLineGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerLineGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          rcases hadj with h | h
          · have hm1 : min ed.1.out.1.1 ed.1.out.2.1 = ed.1.out.1.1 := by omega
            rw [show (⟨min ed.1.out.1.1 ed.1.out.2.1, _⟩ : Fin (e + 1)) = ed.1.out.1 from
                Fin.ext hm1,
              show (⟨min ed.1.out.1.1 ed.1.out.2.1 + 1, _⟩ : Fin (e + 1)) = ed.1.out.2 from
                Fin.ext (by dsimp only; omega), hout]
          · have hm1 : min ed.1.out.1.1 ed.1.out.2.1 = ed.1.out.2.1 := by omega
            rw [show (⟨min ed.1.out.1.1 ed.1.out.2.1, _⟩ : Fin (e + 1)) = ed.1.out.2 from
                Fin.ext hm1,
              show (⟨min ed.1.out.1.1 ed.1.out.2.1 + 1, _⟩ : Fin (e + 1)) = ed.1.out.1 from
                Fin.ext (by dsimp only; omega), Sym2.eq_swap, hout]) }
  have hd0 : T.degree (0 : Fin (e + 1)) = 1 :=
    (@Fintype.card_eq_one_iff { w : T.V // T.tree.Adj (0 : Fin (e + 1)) w }
      (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)).mpr
      ⟨⟨⟨1, by omega⟩, Or.inl rfl⟩, fun ⟨w, hw⟩ =>
        Subtype.ext (Fin.ext (by
          rcases hw with h | h
          · exact h.symm
          · exact absurd h (Nat.succ_ne_zero w.1)))⟩
  have hde : T.degree (Fin.last e) = 1 :=
    (@Fintype.card_eq_one_iff { w : T.V // T.tree.Adj (Fin.last e) w }
      (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)).mpr
      ⟨⟨⟨e - 1, by omega⟩, Or.inr (by dsimp [Fin.last]; omega)⟩, fun ⟨w, hw⟩ =>
        Subtype.ext (Fin.ext (by
          have : w.1 < e + 1 := w.2
          rcases hw with h | h <;> dsimp [Fin.last] at h <;> change w.1 = e - 1 <;> omega))⟩
  have hdi : ∀ v : Fin (e + 1), 0 < v.1 → v.1 < e → T.degree v = 2 := fun v hv1 hv2 =>
    (@Fintype.card_congr (Fin 2) { w : T.V // T.tree.Adj v w }
      inferInstance (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)
      { toFun := fun b => if b.1 = 0 then ⟨⟨v.1 - 1, by omega⟩, Or.inr (by dsimp; omega)⟩
          else ⟨⟨v.1 + 1, by omega⟩, Or.inl rfl⟩
        invFun := fun ⟨w, _⟩ => if w.1 < v.1 then 0 else 1
        left_inv := fun b => Fin.ext (by fin_cases b <;> (dsimp; split_ifs <;> omega))
        right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
          have hlt_or : v.1 + 1 = w.1 ∨ w.1 + 1 = v.1 := hw
          have heq : ∀ (c : Fin 2),
              ((if c.1 = 0 then (⟨⟨v.1 - 1, by omega⟩, Or.inr (by dsimp; omega)⟩ :
                  { u : T.V // T.tree.Adj v u })
                else ⟨⟨v.1 + 1, by omega⟩, Or.inl rfl⟩).1 : Fin (e + 1)).1 =
              if c.1 = 0 then v.1 - 1 else v.1 + 1 := fun c => by
            by_cases hc : c.1 = 0 <;> simp [hc]
          refine (heq (if w.1 < v.1 then 0 else 1)).trans ?_
          by_cases hwv : w.1 < v.1 <;> simp [hwv] <;> omega)) }).symm.trans
      (Fintype.card_fin 2)
  refine ⟨hec, rfl, (btFinrank K T).2.trans ?_⟩
  change (∑ v : Fin (e + 1), T.vertexMult v * T.degree v ^ 2) = _
  rcases eq_or_lt_of_le (show 1 ≤ e by omega) with rfl | he2
  · rw [if_pos rfl, Fin.sum_univ_two, hd0]
    change m * 1 ^ 2 + 1 * T.degree (Fin.last 1) ^ 2 = m + 1; rw [hde]; ring1
  · rw [if_neg (by omega), Fin.sum_univ_castSucc, hde]
    have hvm : ∀ v : Fin (e + 1), v ≠ 0 → T.vertexMult v = 1 := fun v hv => by
      dsimp only [BrauerTree.vertexMult]; exact if_neg hv
    rw [hvm (Fin.last e) (fun h => by have h0 : e = 0 := congrArg Fin.val h; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, hd0]
    have hmid : ∀ j : Fin k, T.vertexMult j.succ.castSucc * T.degree j.succ.castSucc ^ 2 = 4 :=
      fun j => by
        rw [hvm _ (by intro h; have := congrArg Fin.val h; simp at this),
          hdi _ (by simp) (by dsimp; exact Nat.succ_lt_succ j.2)]
        rfl
    have hv0 : T.vertexMult (0 : Fin (k + 2)) = m := by
      dsimp only [BrauerTree.vertexMult]; exact if_pos rfl
    simp only [hmid, hv0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- Sharp lower bound `m + 4 e - 3 <= dim_K B_K(T)` across all Brauer trees with `e >= 2` edges
(attained with equality by `brauerLine e m`). -/
private lemma brauerTreeAlgebra_finrank_ge (K : Type u) [Field K] (T : BrauerTree)
    (he2 : 2 ≤ T.numEdges) :
    T.mult + 4 * T.numEdges - 3 ≤ Module.finrank K (BrauerTreeAlgebra K T) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hdeg_pos : ∀ v : T.V, 1 ≤ T.degree v := fun v => by
    rcases T.hasEdge with ⟨a, b, hab⟩
    have hex : ∃ u : T.V, u ≠ v :=
      if h : a = v then ⟨b, fun hb => T.tree.ne_of_adj hab (h.trans hb.symm)⟩ else ⟨a, h⟩
    rcases hex with ⟨u, huv⟩
    rcases T.isTree.connected v u with ⟨p⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact Fintype.card_pos_iff.mpr ⟨⟨_, hadj⟩⟩
  have hdart_sum : (∑ v : T.V, T.degree v) = Fintype.card T.tree.Dart := by
    dsimp only [BrauerTree.degree]; rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun ⟨v, w, h⟩ => ⟨(v, w), h⟩
        invFun := fun d => ⟨d.fst, d.snd, d.adj⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hdart_two : Fintype.card T.tree.Dart = 2 * T.numEdges := by
    change Fintype.card T.tree.Dart = 2 * Fintype.card T.Edge
    rw [mul_comm, ← Fintype.card_bool, ← Fintype.card_prod]; symm
    refine Fintype.card_congr
      { toFun := fun ⟨ed, b⟩ =>
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : T.tree.Adj ed.1.out.1 ed.1.out.2 :=
            T.tree.mem_edgeSet.mp (hout.symm ▸ ed.2)
          if b then ⟨(ed.1.out.1, ed.1.out.2), hadj⟩ else ⟨(ed.1.out.2, ed.1.out.1), hadj.symm⟩
        invFun := fun d => ⟨⟨d.edge, d.edge_mem⟩, if d.fst = d.edge.out.1 then true else false⟩
        left_inv := fun ⟨ed, b⟩ => by
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : T.tree.Adj ed.1.out.1 ed.1.out.2 :=
            T.tree.mem_edgeSet.mp (hout.symm ▸ ed.2)
          have hne : ed.1.out.1 ≠ ed.1.out.2 := T.tree.ne_of_adj hadj
          cases b <;> simp [SimpleGraph.Dart.edge, Sym2.eq_swap, hout, hne.symm]
        right_inv := fun d => by
          have ho : (d.edge.out.1 = d.fst ∧ d.edge.out.2 = d.snd) ∨
              (d.edge.out.1 = d.snd ∧ d.edge.out.2 = d.fst) :=
            Sym2.eq_iff.mp (show s(d.edge.out.1, d.edge.out.2) = s(d.fst, d.snd) from
              Quot.out_eq d.edge)
          have hne : d.fst ≠ d.snd := T.tree.ne_of_adj d.adj
          rcases ho with ⟨h1', h2'⟩ | h
          · have h1 : d.fst = d.edge.out.1 := h1'.symm
            have h2 : d.snd = d.edge.out.2 := h2'.symm
            simp only [h1, ↓reduceIte]
            apply SimpleGraph.Dart.ext; exact (Prod.ext h1.symm h2.symm)
          · have h1 : d.snd = d.edge.out.1 := h.1.symm
            have h2 : d.fst = d.edge.out.2 := h.2.symm
            have hne' : d.fst ≠ d.edge.out.1 := fun hc => hne (hc.trans h1.symm)
            simp only [hne', ↓reduceIte, Bool.false_eq_true]
            apply SimpleGraph.Dart.ext; exact Prod.ext h2.symm h1.symm }
  have hvcard : Fintype.card T.V = T.numEdges + 1 := by
    have h1 := T.isTree.card_edgeFinset
    have h2 : T.tree.edgeFinset.card = T.numEdges := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
    omega
  have hsq : ∀ v : T.V, 3 * T.degree v ≤ T.degree v ^ 2 + 2 := fun v => by
    have hd := hdeg_pos v
    rcases eq_or_lt_of_le hd with h1 | h2
    · rw [← h1]; norm_num
    · rcases eq_or_lt_of_le (show 2 ≤ T.degree v by omega) with h2' | h3
      · rw [← h2']; norm_num
      · nlinarith
  have hsum_sq : 4 * T.numEdges - 2 ≤ ∑ v : T.V, T.degree v ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun v _ => hsq v
    rw [← Finset.mul_sum, hdart_sum, hdart_two, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, hvcard, smul_eq_mul] at h1
    omega
  have hextra : T.mult - 1 + ∑ v : T.V, T.degree v ^ 2 ≤
      ∑ v : T.V, T.vertexMult v * T.degree v ^ 2 := by
    have hpt : ∀ v : T.V, (if v = T.vStar then T.mult - 1 else 0) + T.degree v ^ 2 ≤
        T.vertexMult v * T.degree v ^ 2 := fun v => by
      dsimp [BrauerTree.vertexMult]
      by_cases hv : v = T.vStar
      · rw [if_pos hv, if_pos hv]
        have hd1 : 1 ≤ T.degree v ^ 2 := by have := hdeg_pos v; nlinarith
        have hm1 := T.mult_pos
        have : T.mult * T.degree v ^ 2 = (T.mult - 1) * T.degree v ^ 2 + T.degree v ^ 2 := by
          rw [← add_one_mul, Nat.sub_add_cancel hm1]
        nlinarith
      · rw [if_neg hv, if_neg hv, zero_add, one_mul]
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
    simpa [Finset.sum_add_distrib] using h2
  rw [(btFinrank K T).2]; have := T.mult_pos; omega

/-! ## Section 8. Main theorems resolving Question 1 and Question 2 of MathOverflow 345357 -/

/-- Universal basic-module classification and enumeration for `SplitStableTube`. -/
private lemma SplitStableTube.basic_counts {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {e h : ℕ} (T : SplitStableTube K A e h) :
    (∀ (M : Type u) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
      [FiniteDimensional K M], IsNCR A M → IsPNCR K A M) ∧
    HasBasicNCRCount K A
      (@Finset.filter _ (fun S : Finset (Fin e × Fin h) => CoParetoAcyclic e h T.he S)
        (Classical.decPred _) Finset.univ).card ∧
    (∀ d : ℤ, HasBasicFaithfulCartanDetCount K A d
      (Finset.univ.filter fun S : Finset (Fin e × Fin h) =>
        ((stableMeshMatrix e h).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
          d).card) := by
  classical
  let _ := T.instAG; let _ := T.instModK; let _ := T.instModA
  let _ := T.instTower; let _ := T.instFD
  have hncr_pncr : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
      [FiniteDimensional K M], IsNCR A M → IsPNCR K A M := by
    intro M _ _ _ _ _ ⟨hf, hg⟩
    let _ := hf
    rcases T.faithful_support M with ⟨S, N, idx, hsupp, ⟨eM⟩⟩
    have hac := (T.hasFiniteGlobalDim_iff S idx hsupp eM).mp hg
    have hcd := T.hasCartanDet_of_decomp S idx hsupp eM
    rw [stableMesh_minor_eq_transfer_det T.he S, coParetoAcyclic_det_eq_one T.he T.hh hac] at hcd
    exact ⟨hf, hcd⟩
  have hind : ∀ x, IsIndecomposableModule A (T.obj x) := fun x => by
    have hloc := isSplitLocalAlg_isLocalRing (T.splitLocal x)
    have hnt : Nontrivial (T.obj x) := by
      refine (subsingleton_or_nontrivial (T.obj x)).resolve_left fun hs => ?_
      let _ := hs; have _ := (T.splitLocal x).1
      exact one_ne_zero (α := Module.End A (T.obj x)) (LinearMap.ext fun y => Subsingleton.elim _ _)
    refine ⟨hnt, fun U V _ _ _ _ ⟨eq⟩ => ?_⟩
    let p : Module.End A (T.obj x) :=
      eq.toLinearMap.comp
        ((LinearMap.inl A U V).comp ((LinearMap.fst A U V).comp eq.symm.toLinearMap))
    let q : Module.End A (T.obj x) :=
      eq.toLinearMap.comp
        ((LinearMap.inr A U V).comp ((LinearMap.snd A U V).comp eq.symm.toLinearMap))
    have hpq : p + q = 1 := LinearMap.ext fun z => by
      change eq ((eq.symm z).1, 0) + eq (0, (eq.symm z).2) = z
      rw [← map_add]; simp
    let _ := hloc
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hpq with hu | hu
    · refine Or.inr ⟨fun v₁ v₂ => ?_⟩
      have h1 : p (eq (0, v₁)) = p (eq (0, v₂)) := by
        change eq ((eq.symm (eq (0, v₁))).1, 0) = eq ((eq.symm (eq (0, v₂))).1, 0); simp
      rcases hu with ⟨u, hu'⟩
      have h2 := congrArg u.inv h1
      change (u.inv * p) (eq (0, v₁)) = (u.inv * p) (eq (0, v₂)) at h2
      rw [← hu', u.inv_val] at h2
      exact (Prod.mk.inj (eq.injective h2)).2
    · refine Or.inl ⟨fun u₁ u₂ => ?_⟩
      have h1 : q (eq (u₁, 0)) = q (eq (u₂, 0)) := by
        change eq (0, (eq.symm (eq (u₁, 0))).2) = eq (0, (eq.symm (eq (u₂, 0))).2); simp
      rcases hu with ⟨u, hu'⟩
      have h2 := congrArg u.inv h1
      change (u.inv * q) (eq (u₁, 0)) = (u.inv * q) (eq (u₂, 0)) at h2
      rw [← hu', u.inv_val] at h2
      exact (Prod.mk.inj (eq.injective h2)).1
  have hcl_basic : ∀ S, IsBasicModule A (T.clusterMod S) := fun S =>
    ⟨clusterCard S, fun i => T.obj (clusterEnum S i).1, fun _ => inferInstance,
      fun _ => inferInstance, fun i => hind _,
      fun i j hij => (clusterEnum S).injective (Subtype.ext (T.noniso _ _ hij)),
      ⟨LinearEquiv.refl A _⟩⟩
  have hbasic_rep : ∀ (N : Type u) [AddCommGroup N] [Module K N] [Module A N]
      [IsScalarTower K A N] [FiniteDimensional K N],
      IsBasicModule A N → FaithfulSMul A N →
      ∃ S : Finset (Fin e × Fin h), Nonempty (N ≃ₗ[A] T.clusterMod S) := by
    rintro N _ _ _ _ _ ⟨r, X, iAG, iMA, hXi, hXni, ⟨eN⟩⟩ hNf
    let _ := iAG; let _ := iMA
    have hXsingle : ∀ i : Fin r, ∃ x, Nonempty (X i ≃ₗ[A] T.obj x) := fun i => by
      let emb : X i →ₗ[A] N := eN.symm.toLinearMap.comp (LinearMap.single A X i)
      let prj : N →ₗ[A] X i := (LinearMap.proj i).comp eN.toLinearMap
      have hpe : ∀ z, prj (emb z) = z := fun z => by simp [emb, prj]
      let sub : Submodule A N := LinearMap.range emb
      let subK : Submodule K N :=
        { carrier := sub.carrier, add_mem' := sub.add_mem', zero_mem' := sub.zero_mem'
          smul_mem' := fun c _ hz => by
            rw [← algebraMap_smul A c]; exact sub.smul_mem (algebraMap K A c) hz }
      have _ : FiniteDimensional K subK := inferInstance
      let _ : Module K sub := subK.module
      have _ : IsScalarTower K A sub := IsScalarTower.of_algebraMap_smul fun c z =>
        Subtype.ext (algebraMap_smul A c z.1)
      have _ : FiniteDimensional K sub := (inferInstance : FiniteDimensional K subK)
      have eSub : X i ≃ₗ[A] sub := LinearEquiv.ofInjective emb (Function.LeftInverse.injective hpe)
      rcases T.decomp sub with ⟨k, idx, ⟨eS⟩⟩
      let eAll : X i ≃ₗ[A] ∀ b : Fin k, T.obj (idx b) := eSub.trans eS
      rcases k with _ | k'
      · exfalso; rcases (hXi i).1 with ⟨z₁, z₂, hne⟩
        exact hne (eAll.injective (funext fun b => Fin.elim0 b))
      · rcases k' with _ | k''
        · exact ⟨idx 0, ⟨eAll.trans
            { toFun := fun f => f 0
              invFun := fun x b => (show idx 0 = idx b from congrArg idx (Fin.eq_zero b).symm) ▸ x
              left_inv := fun f => funext fun b => by fin_cases b; rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }⟩⟩
        · exfalso
          let splitE : (T.obj (idx 0) × (∀ b : Fin (k'' + 1), T.obj (idx b.succ))) ≃ₗ[A]
              (∀ b : Fin (k'' + 2), T.obj (idx b)) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun f => (f 0, Fin.tail f)
              left_inv := fun _ => by simp
              right_inv := fun f => Fin.cons_self_tail f
              map_add' := fun p q => funext fun b => Fin.cases rfl (fun _ => rfl) b
              map_smul' := fun a p => funext fun b => Fin.cases rfl (fun _ => rfl) b }
          rcases (hXi i).2 _ _ ⟨splitE.trans eAll.symm⟩ with hs | hs
          · let _ := hs; rcases (hind (idx 0)).1 with ⟨u, v, huv⟩; exact huv (Subsingleton.elim u v)
          · rcases (hind (idx (0 : Fin (k'' + 1)).succ)).1 with ⟨u, v, huv⟩
            have h0 := congrFun (hs.elim
              (Pi.single (0 : Fin (k'' + 1)) u) (Pi.single (0 : Fin (k'' + 1)) v)) 0
            simp only [Pi.single_eq_same] at h0; exact huv h0
    choose g hg using hXsingle
    have hginj : Function.Injective g := fun i j hij =>
      hXni i j ⟨(Classical.choice (hg i)).trans (hij ▸ (Classical.choice (hg j)).symm)⟩
    let eG : N ≃ₗ[A] ∀ i : Fin r, T.obj (g i) :=
      eN.trans (LinearEquiv.piCongrRight fun i => Classical.choice (hg i))
    have hGf : FaithfulSMul A (∀ i : Fin r, T.obj (g i)) :=
      ⟨fun {a₁ a₂} h => hNf.eq_of_smul_eq_smul fun m =>
        eG.injective (by rw [map_smul, map_smul, h (eG m)])⟩
    have hallP : ∀ i : Fin e, ∃ a, g a = Sum.inl i := (T.faithful_iff g).mp hGf
    let S : Finset (Fin e × Fin h) := Finset.univ.filter fun u => ∃ a, g a = Sum.inr u
    have hsupp : ∀ x, (∃ a, g a = x) ↔ inTubeCluster S x := fun x => by
      rcases x with i | u
      · exact ⟨fun _ => trivial, fun _ => hallP i⟩
      · simp [S, inTubeCluster]
    let bij : Fin r ≃ {x // inTubeCluster S x} :=
      Equiv.ofBijective (fun a => ⟨g a, (hsupp (g a)).mp ⟨a, rfl⟩⟩)
        ⟨fun a b h => hginj (congrArg Subtype.val h),
          fun ⟨x, hx⟩ => let ⟨a, ha⟩ := (hsupp x).mpr hx; ⟨a, Subtype.ext ha⟩⟩
    let σ : Fin r ≃ Fin (clusterCard S) := bij.trans (clusterEnum S).symm
    have hgx : ∀ a, (clusterEnum S (σ a)).1 = g a := fun a => by
      dsimp only [σ, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; rfl
    have hgk : ∀ k, g (σ.symm k) = (clusterEnum S k).1 := fun k => by
      rw [← hgx (σ.symm k), σ.apply_symm_apply]
    let cObj : ∀ {x y}, x = y → T.obj x ≃ₗ[A] T.obj y := by
      rintro _ _ rfl; exact LinearEquiv.refl A _
    have hcObj_tr : ∀ {x y z} (p : x = y) (q : y = z) (w : T.obj x),
        cObj q (cObj p w) = cObj (p.trans q) w := by rintro _ _ _ rfl rfl _; rfl
    exact ⟨S, ⟨eG.trans
      { toFun := fun f k => cObj (hgk k) (f (σ.symm k))
        invFun := fun f a => cObj (hgx a) (f (σ a))
        left_inv := fun f => funext fun a => by
          dsimp only; rw [hcObj_tr]
          exact (show ∀ {a' : Fin r} (ha : a' = a) (p : g a' = g a),
              cObj p (f a') = f a from by rintro _ rfl _; rfl) (σ.symm_apply_apply a) _
        right_inv := fun f => funext fun k => by
          dsimp only; rw [hcObj_tr]
          exact (show ∀ {k'} (_ : k' = k) (p : (clusterEnum S k').1 = (clusterEnum S k).1),
              cObj p (f k') = f k from by rintro _ rfl _; rfl) (σ.apply_symm_apply k) _
        map_add' := fun f₁ f₂ => funext fun k => map_add _ _ _
        map_smul' := fun r' f => funext fun k => map_smul _ _ _ }⟩⟩
  let packFilt (P : Finset (Fin e × Fin h) → Prop) (dp : DecidablePred P) :
      Fin (@Finset.filter _ P dp Finset.univ).card ≃ {S : Finset (Fin e × Fin h) // P S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (@Finset.filter _ P dp Finset.univ))).symm.trans
      { toFun := fun x => ⟨x.1, ((@Finset.mem_filter _ P dp _ _).mp x.2).2⟩
        invFun := fun x => ⟨x.1, (@Finset.mem_filter _ P dp _ _).mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨hncr_pncr, ?_, fun d => ?_⟩
  · let eqF := packFilt (fun S => CoParetoAcyclic e h T.he S) (Classical.decPred _)
    refine ⟨fun i => T.clusterMod (eqF i).1, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => inferInstance, fun i => (T.clusterMod_spec (eqF i).1).1,
      fun i => ⟨hcl_basic _, (T.clusterMod_spec (eqF i).1).2.2.2.mpr (eqF i).2⟩,
      fun i j hij => eqF.injective (Subtype.ext ((T.clusterMod_iso_iff _ _).mp hij)),
      fun N _ _ _ _ _ hb hn => ?_⟩
    rcases hbasic_rep N hb hn.1 with ⟨S, ⟨eS⟩⟩
    have hac : CoParetoAcyclic e h T.he S := by
      have hsupp : ∀ x, (∃ i, (clusterEnum S i).1 = x) ↔ inTubeCluster S x := fun x =>
        ⟨fun ⟨i, hi⟩ => hi ▸ (clusterEnum S i).2,
          fun hx => ⟨(clusterEnum S).symm ⟨x, hx⟩, by simp⟩⟩
      exact (T.hasFiniteGlobalDim_iff S (fun i => (clusterEnum S i).1) hsupp eS).mp hn.2
    refine ⟨eqF.symm ⟨S, hac⟩, ?_⟩
    exact (show ∀ S', S' = S → Nonempty (N ≃ₗ[A] T.clusterMod S') from
      by rintro _ rfl; exact ⟨eS⟩) _ (congrArg Subtype.val (eqF.apply_symm_apply _))
  · let eqF := packFilt (fun S =>
      ((stableMeshMatrix e h).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = d)
      inferInstance
    refine ⟨fun i => T.clusterMod (eqF i).1, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => inferInstance, fun i => (T.clusterMod_spec (eqF i).1).1,
      fun i => ⟨hcl_basic _, (T.clusterMod_spec (eqF i).1).2.1,
        by have h0 := (T.clusterMod_spec (eqF i).1).2.2.1; rwa [(eqF i).2] at h0⟩,
      fun i j hij => eqF.injective (Subtype.ext ((T.clusterMod_iso_iff _ _).mp hij)),
      fun N _ _ _ _ _ hb ⟨hf, hcd⟩ => ?_⟩
    rcases hbasic_rep N hb hf with ⟨S, ⟨eS⟩⟩
    have hsupp : ∀ x, (∃ i, (clusterEnum S i).1 = x) ↔ inTubeCluster S x := fun x =>
      ⟨fun ⟨i, hi⟩ => hi ▸ (clusterEnum S i).2,
        fun hx => ⟨(clusterEnum S).symm ⟨x, hx⟩, by simp⟩⟩
    have hdS := hasCartanDet_unique (
      T.hasCartanDet_of_decomp S (fun k => (clusterEnum S k).1) hsupp eS) hcd
    exact ⟨eqF.symm ⟨S, hdS⟩, (show ∀ S', S' = S → Nonempty (N ≃ₗ[A] T.clusterMod S') from
      by rintro _ rfl; exact ⟨eS⟩) _ (congrArg Subtype.val (eqF.apply_symm_apply _))⟩

private lemma hasBasicFaithfulCartanDetCount_unique {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {d : ℤ} {c₁ c₂ : ℕ} (h₁ : HasBasicFaithfulCartanDetCount K A d c₁)
    (h₂ : HasBasicFaithfulCartanDetCount K A d c₂) : c₁ = c₂ := by
  have hle : ∀ {a b : ℕ}, HasBasicFaithfulCartanDetCount K A d a →
      HasBasicFaithfulCartanDetCount K A d b → a ≤ b := by
    rintro a b ⟨M₁, _, _, _, _, _, hp₁, hni₁, _⟩ ⟨M₂, _, _, _, _, _, _, _, hr₂⟩
    choose f hf using fun i : Fin a => hr₂ (M₁ i) (hp₁ i).1 (hp₁ i).2
    simpa using Fintype.card_le_of_injective f fun i j hij =>
      hni₁ i j ⟨(Classical.choice (hf i)).trans (hij ▸ (Classical.choice (hf j)).symm)⟩
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

private lemma hasBasicNCRCount_unique {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {c₁ c₂ : ℕ} (h₁ : HasBasicNCRCount K A c₁) (h₂ : HasBasicNCRCount K A c₂) : c₁ = c₂ := by
  have hle : ∀ {a b : ℕ}, HasBasicNCRCount K A a → HasBasicNCRCount K A b → a ≤ b := by
    rintro a b ⟨M₁, _, _, _, _, _, hp₁, hni₁, _⟩ ⟨M₂, _, _, _, _, _, _, _, hr₂⟩
    choose f hf using fun i : Fin a => hr₂ (M₁ i) (hp₁ i).1 (hp₁ i).2
    simpa using Fintype.card_le_of_injective f fun i j hij =>
      hni₁ i j ⟨(Classical.choice (hf i)).trans (hij ▸ (Classical.choice (hf j)).symm)⟩
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- Baseline theorem (`e = 1`): over every field `K` and for every `n >= 1`, the truncated
polynomial algebra `K[X] / (X^n)` is both great and unimodularly great. -/
theorem truncatedPolynomial_isGreatAlgebra (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    IsGreatAlgebra K (Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) ∧
    IsUnimodularGreatAlgebra K
      (Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) := by
  have eq := isGreatAlgebra_of_algEquiv (cyclicNakayamaOneEquivTruncPoly K hn)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 := cyclicNakayama_loewyOne_unimodularGreat K Nat.one_pos
    exact ⟨eq.1.mp h1.1, eq.2.mp h1.2⟩
  · obtain ⟨h, rfl⟩ : ∃ h, n = h + 1 := ⟨n - 1, by omega⟩
    let ST := nakSplitStableTube K Nat.one_pos (show 0 < h by omega)
    exact ⟨eq.1.mp (ST.isGreatAlgebra_classification.mpr (Or.inl rfl)),
      eq.2.mp (ST.isUnimodularGreatAlgebra_classification.mpr (Or.inl rfl))⟩

/-- One-way implication `NCR -> PNCR` for every connected self-injective cyclic Nakayama algebra
`N_K(e, L)` (`e >= 1`, `L >= 1`) over every field `K`: every finite-dimensional NCR has Cartan
determinant `+1`. -/
theorem cyclicNakayama_ncr_imp_pncr (K : Type u) [Field K] {e L : ℕ} (he : 1 ≤ e) (hL : 1 ≤ L)
    (M : Type u) [AddCommGroup M] [Module K M] [Module (CyclicNakayamaAlgebra K e L) M]
    [IsScalarTower K (CyclicNakayamaAlgebra K e L) M] [FiniteDimensional K M] :
    IsNCR (CyclicNakayamaAlgebra K e L) M → IsPNCR K (CyclicNakayamaAlgebra K e L) M := by
  rcases eq_or_lt_of_le hL with rfl | hL2
  · exact ((cyclicNakayama_loewyOne_unimodularGreat K he).1 M).mp
  · obtain ⟨h, rfl⟩ : ∃ h, L = h + 1 := ⟨L - 1, by omega⟩
    exact (nakSplitStableTube K he (by omega)).basic_counts.1 M

/-- Unimodular Jacobi complementary minor theorem for `N_K(e, h + 1)` (`e >= 1`, `h >= 1`): the
Cartan determinants of basic faithful `N_K(e, h + 1)`-modules match the principal complementary
minors `det M_st(e, h)_{S^c, S^c}` of the stable Auslander-Reiten mesh matrix with exact
multiplicity. -/
theorem cyclicNakayama_cartanDet_eq_stableMesh_minor (K : Type u) [Field K] {e h : ℕ}
    (he : 1 ≤ e) (hh : 1 ≤ h) (d : ℤ) :
    HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e (h + 1)) d
      (Finset.univ.filter fun S : Finset (Fin e × Fin h) =>
        ((stableMeshMatrix e h).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
          d).card :=
  (nakSplitStableTube K he hh).basic_counts.2.2 d

/-- Complete classification of great connected self-injective cyclic Nakayama algebras `N_K(e, L)`
(`e >= 1`, `L >= 2`) over an arbitrary field `K`: `N_K(e, L)` is great if and only if `e = 1`,
`L = 2`, `L = 3`, `(e, L) = (2, 4)`, or `(e, L) = (3, 4)`. -/
theorem cyclicNakayama_isGreatAlgebra_iff (K : Type u) [Field K] {e L : ℕ}
    (he : 1 ≤ e) (hL : 2 ≤ L) :
    IsGreatAlgebra K (CyclicNakayamaAlgebra K e L) ↔
      e = 1 ∨ L = 2 ∨ L = 3 ∨ (e = 2 ∧ L = 4) ∨ (e = 3 ∧ L = 4) := by
  obtain ⟨h, rfl⟩ : ∃ h, L = h + 1 := ⟨L - 1, by omega⟩
  rw [(nakSplitStableTube K he (by omega)).isGreatAlgebra_classification]; omega

/-- Complete classification of unimodularly great connected self-injective cyclic Nakayama algebras
`N_K(e, L)` (`e >= 1`, `L >= 2`) over an arbitrary field `K`: `N_K(e, L)` is unimodularly great if
and only if `e = 1`, `L = 2`, `L = 3`, or `(e, L) = (2, 4)` (the sporadic case `(3, 4)` fails
unimodular greatness due to basic faithful non-NCR modules of Cartan determinant `-1`). -/
theorem cyclicNakayama_isUnimodularGreatAlgebra_iff (K : Type u) [Field K] {e L : ℕ}
    (he : 1 ≤ e) (hL : 2 ≤ L) :
    IsUnimodularGreatAlgebra K (CyclicNakayamaAlgebra K e L) ↔
      e = 1 ∨ L = 2 ∨ L = 3 ∨ (e = 2 ∧ L = 4) := by
  obtain ⟨h, rfl⟩ : ∃ h, L = h + 1 := ⟨L - 1, by omega⟩
  rw [(nakSplitStableTube K he (by omega)).isUnimodularGreatAlgebra_classification]; omega

private lemma cyclicNakayama_finrank_nonlocal_noncomm (K : Type u) [Field K] {e L : ℕ}
    (he2 : 2 ≤ e) (hL2 : 2 ≤ L) :
    FiniteDimensional K (CyclicNakayamaAlgebra K e L) ∧
    Module.finrank K (CyclicNakayamaAlgebra K e L) = e * L ∧
    ¬ IsLocalRing (CyclicNakayamaAlgebra K e L) ∧
    ∃ a b : CyclicNakayamaAlgebra K e L, a * b ≠ b * a := by
  have he : 0 < e := by omega
  have hL : 0 < L := by omega
  rcases nakAlgebra_span_and_indep K he hL with ⟨hsp, hind⟩
  let eqP := finProdFinEquiv (m := e) (n := L)
  let v : Fin (e * L) → CyclicNakayamaAlgebra K e L :=
    fun p => nakPath K e L (eqP.symm p).2.1 (eqP.symm p).1
  have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun g hg p => by
    have h0 : (∑ i : Fin e, ∑ k : Fin L, g (eqP (i, k)) • nakPath K e L k.1 i) = 0 := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eqP _ (fun q => g q • v q) fun p => by
        dsimp only [v]; rw [eqP.symm_apply_apply]).trans hg
    simpa using congrFun (congrFun (hind _ h0) (eqP.symm p).1) (eqP.symm p).2
  have htop : Submodule.span K (Set.range v) = ⊤ := Submodule.eq_top_iff'.mpr fun a => by
    rcases hsp a with ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨eqP (i, k), ?_⟩)
    simp [v]
  let bas : Module.Basis (Fin (e * L)) K (CyclicNakayamaAlgebra K e L) :=
    Module.Basis.mk hli htop.ge
  have _ : FiniteDimensional K (CyclicNakayamaAlgebra K e L) := Module.Finite.of_basis bas
  have hfr : Module.finrank K (CyclicNakayamaAlgebra K e L) = e * L := by
    rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
  have hbasis_ne : ∀ (i : Fin e) (k : Fin L), nakPath K e L k.1 i ≠ 0 := fun i k h0 => by
    have := congrFun (congrFun (hind (fun j r => if j = i ∧ r = k then 1 else 0) (by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Finset.sum_eq_single k (fun r _ hr => by simp [hr]) (by simp)]
      simp [h0])) i) k
    simp at this
  rcases nakAlgebra_rels K (L := L) he with ⟨hid, hor, _, has, hat, _, hp0, hps⟩
  let e0 := nakIdem K e L ⟨0, he⟩
  let e1 := nakIdem K e L ⟨1, he2⟩
  let a0 := nakArr K e L ⟨0, he⟩
  have hne01 : (⟨0, he⟩ : Fin e) ≠ ⟨1, he2⟩ :=
    fun h => by have := congrArg Fin.val h; simp at this
  have he0_ne : e0 ≠ 0 := by dsimp only [e0]; rw [← hp0]; exact hbasis_ne ⟨0, he⟩ ⟨0, hL⟩
  have he1_ne : e1 ≠ 0 := by dsimp only [e1]; rw [← hp0]; exact hbasis_ne ⟨1, he2⟩ ⟨0, hL⟩
  have ha0_eq : a0 = nakPath K e L 1 ⟨0, he⟩ := by rw [hps 0, hp0, hat]
  have ha0_ne : a0 ≠ 0 := by rw [ha0_eq]; exact hbasis_ne ⟨0, he⟩ ⟨1, hL2⟩
  have hnloc : ¬ IsLocalRing (CyclicNakayamaAlgebra K e L) := fun hloc => by
    let _ := hloc
    have hmul0 : e0 * (1 - e0) = 0 := by rw [mul_sub, mul_one, hid, sub_self]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show e0 + (1 - e0) = 1 by abel) with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · have h1 : (1 - e0) * e1 = 0 := by
        have := congrArg (u.inv * ·) hmul0
        simp only [← mul_assoc, ← hu, u.inv_val, one_mul, mul_zero] at this
        rw [← hu, this, zero_mul]
      rw [sub_mul, one_mul, hor _ _ hne01, sub_zero] at h1; exact he1_ne h1
    · have := congrArg (· * u.inv) hmul0
      simp only [mul_assoc, ← hu, u.val_inv, mul_one, zero_mul] at this
      exact he0_ne this
  have hncomm : e0 * a0 ≠ a0 * e0 := by
    have hsh1 : nakShift he ⟨0, he⟩ 1 = ⟨1, he2⟩ :=
      Fin.ext (by dsimp [nakShift]; rw [Nat.mod_eq_of_lt he2])
    have hr0 : a0 * e0 = 0 := by
      dsimp only [a0, e0]; rw [← hat ⟨0, he⟩, hsh1, mul_assoc, hor _ _ hne01.symm, mul_zero]
    rw [has, hr0]; exact ha0_ne
  exact ⟨inferInstance, hfr, hnloc, ⟨e0, a0, hncomm⟩⟩

/-- Affirmative resolution of Question 1 of MathOverflow 345357: over every field `K`, the two
infinite families `N_K(e, 2)` and `N_K(e, 3)` (`e >= 2`) are non-local, non-commutative great and
unimodularly great algebras of dimensions `2 e` and `3 e`, `N_K(e, 2)` has exactly `2^e - 1` basic
NCRs, and `N_K(e, 3)` is furthermore non-symmetric Frobenius for every `e >= 3`. -/
theorem question1_infinite_nontrivial_great_families (K : Type u) [Field K] (e : ℕ) (he : 2 ≤ e) :
    (IsGreatAlgebra K (CyclicNakayamaAlgebra K e 2) ∧
      IsUnimodularGreatAlgebra K (CyclicNakayamaAlgebra K e 2) ∧
      Module.finrank K (CyclicNakayamaAlgebra K e 2) = 2 * e ∧
      ¬ IsLocalRing (CyclicNakayamaAlgebra K e 2) ∧
      (∃ a b : CyclicNakayamaAlgebra K e 2, a * b ≠ b * a) ∧
      HasBasicNCRCount K (CyclicNakayamaAlgebra K e 2) (2 ^ e - 1)) ∧
    (IsGreatAlgebra K (CyclicNakayamaAlgebra K e 3) ∧
      IsUnimodularGreatAlgebra K (CyclicNakayamaAlgebra K e 3) ∧
      Module.finrank K (CyclicNakayamaAlgebra K e 3) = 3 * e ∧
      ¬ IsLocalRing (CyclicNakayamaAlgebra K e 3) ∧
      (∃ a b : CyclicNakayamaAlgebra K e 3, a * b ≠ b * a) ∧
      (3 ≤ e → ¬ IsSymmetricAlgebra K (CyclicNakayamaAlgebra K e 3))) := by
  have he1 : 1 ≤ e := by omega
  rcases cyclicNakayama_finrank_nonlocal_noncomm K he (L := 2) le_rfl with ⟨_, hf2, hl2, hc2⟩
  rcases cyclicNakayama_finrank_nonlocal_noncomm K he (L := 3) (by omega) with ⟨_, hf3, hl3, hc3⟩
  have hcard2 : HasBasicNCRCount K (CyclicNakayamaAlgebra K e 2) (2 ^ e - 1) := by
    classical
    have hbc := (nakSplitStableTube K he1 Nat.one_pos).basic_counts.2.1
    have hfc : (Finset.univ.filter fun S : Finset (Fin e × Fin 1) =>
        CoParetoAcyclic e 1 he1 S).card = 2 ^ e - 1 := by
      have heq : (Finset.univ.filter fun S : Finset (Fin e × Fin 1) =>
          CoParetoAcyclic e 1 he1 S) = Finset.univ.erase ∅ := by
        ext S; simp [(tube_heightOne_classify he1).2.2 S, Finset.nonempty_iff_ne_empty]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
        Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one]
    exact hfc ▸ hbc
  have hnsym : 3 ≤ e → ¬ IsSymmetricAlgebra K (CyclicNakayamaAlgebra K e 3) := by
    rintro he3 ⟨τ, hsym, hnd⟩
    rcases nakAlgebra_span_and_indep K (L := 3) he1 (by omega) with ⟨hsp, hind⟩
    rcases nakAlgebra_rels K (L := 3) he1 with ⟨_, hor, _, _, _, hnil, hp0, _⟩
    let a := nakPath K e 3 2 ⟨0, he1⟩
    have ha_ne : a ≠ 0 := fun h0 => one_ne_zero (α := K) (by
      have := congrFun (congrFun (hind (fun j r =>
          if j = ⟨0, he1⟩ ∧ r = (2 : Fin 3) then 1 else 0) (by
        rw [Finset.sum_eq_single ⟨0, he1⟩ (fun j _ hj => by simp [hj]) (by simp),
          Finset.sum_eq_single (2 : Fin 3) (fun r _ hr => by simp [hr]) (by simp)]
        simp [a, h0])) ⟨0, he1⟩) 2
      simp at this)
    rcases hnd a ha_ne with ⟨b, hb⟩; apply hb
    rcases hsp b with ⟨c, rfl⟩
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    have h0 : τ (a * nakPath K e 3 k.1 i) = 0 := by
      rw [nakPath_mul he1]
      by_cases hsh : i = nakShift he1 ⟨0, he1⟩ 2
      · rw [if_pos hsh]
        rcases eq_or_ne k.1 0 with hk0 | hkp
        · have ha1 : a * nakPath K e 3 0 i = a := by
            rw [nakPath_mul he1, if_pos hsh, add_zero]
          have h0a : nakPath K e 3 0 ⟨0, he1⟩ * a = a := by
            rw [nakPath_mul he1, if_pos (Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt he1])),
              zero_add]
          rw [hk0, add_zero]; change τ a = 0
          rw [← ha1, hsym, ← h0a, ← mul_assoc, hp0, hp0,
            hor i ⟨0, he1⟩ (fun h => by
            have := congrArg Fin.val (hsh.symm.trans h)
            simp [nakShift, Nat.mod_eq_of_lt he3] at this), zero_mul, map_zero]
        · have hge : 3 ≤ 2 + k.1 := by omega
          have hnil_ge : ∀ m, 3 ≤ m → ∀ j : Fin e, nakPath K e 3 m j = 0 := fun m hm j => by
            have hpm := nakPath_mul (K := K) (L := 3) he1 3 (m - 3) j (nakShift he1 j 3)
            rw [if_pos rfl, hnil, zero_mul] at hpm
            rw [show m = 3 + (m - 3) by omega]; exact hpm.symm
          rw [hnil_ge _ hge, map_zero]
      · rw [if_neg hsh, map_zero]
    rw [h0, mul_zero]
  exact ⟨⟨(cyclicNakayama_isGreatAlgebra_iff K he1 le_rfl).mpr (Or.inr (Or.inl rfl)),
      (cyclicNakayama_isUnimodularGreatAlgebra_iff K he1 le_rfl).mpr (Or.inr (Or.inl rfl)),
      by omega, hl2, hc2, hcard2⟩,
    ⟨(cyclicNakayama_isGreatAlgebra_iff K he1 (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (cyclicNakayama_isUnimodularGreatAlgebra_iff K he1 (by omega)).mpr
        (Or.inr (Or.inr (Or.inl rfl))),
      by omega, hl3, hc3, hnsym⟩⟩

/-- Closed-form basic NCR enumeration and full `{0, 1, 2, 3}` Cartan-determinant spectrum of the
Loewy-length-`3` cyclic Nakayama algebra `N_K(e, 3)` (`e >= 1`) over every field `K`. -/
theorem cyclicNakayama_loewyThree_cartanDet_spectrum (K : Type u) [Field K] (e : ℕ) (he : 1 ≤ e) :
    ∃ c0 c1 c2 c3 : ℕ,
      HasBasicNCRCount K (CyclicNakayamaAlgebra K e 3) c1 ∧
      HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e 3) 0 c0 ∧
      HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e 3) 1 c1 ∧
      HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e 3) 2 c2 ∧
      HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e 3) 3 c3 ∧
      (c1 : ℤ) = loewyThreeBasicNCRCount e ∧
      2 * (c0 : ℤ) = Matrix.trace (loewyThreeUnsignedTransfer ^ e) +
        Matrix.trace (loewyThreeSignedTransfer ^ e) - (if 3 ∣ e then 4 else 0) ∧
      2 * (c2 : ℤ) = Matrix.trace (loewyThreeUnsignedTransfer ^ e) -
        Matrix.trace (loewyThreeSignedTransfer ^ e) ∧
      c3 = (if 3 ∣ e then 0 else 1) ∧
      (∀ d : ℤ, d ≠ 0 → d ≠ 1 → d ≠ 2 → d ≠ 3 →
        HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K e 3) d 0) := by
  classical
  rcases (nakSplitStableTube K he (h := 2) (by omega)).basic_counts with ⟨_, hncr, hdet⟩
  rcases tube_heightTwo_classify_and_spectrum he with ⟨hiff, h1, h0, h2, h3, hoth⟩
  have hfc : ∀ d : ℤ,
      (Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
        ((stableMeshMatrix e 2).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
          d).card =
      (Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
        (1 - tubeTransfer e 2 he S).det = d).card := fun d =>
    congrArg Finset.card (Finset.ext fun S => by simp [stableMesh_minor_eq_transfer_det he S])
  have h1eq : (Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
      CoParetoAcyclic e 2 he S).card =
      (Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
        (1 - tubeTransfer e 2 he S).det = 1).card :=
    congrArg Finset.card (Finset.ext fun S => by simp [hiff S])
  refine ⟨_, _, _, _, h1eq ▸ hncr, hfc 0 ▸ hdet 0, hfc 1 ▸ hdet 1, hfc 2 ▸ hdet 2,
    hfc 3 ▸ hdet 3, h1, h0, h2,
    by by_cases h3d : 3 ∣ e
       · have h3e : e % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3d
         simp only [h3d, ↓reduceIte] at h3 ⊢; omega
       · simp only [h3d, ↓reduceIte] at h3 ⊢; omega,
    fun d hd0 hd1 hd2 hd3 => ?_⟩
  have hz : (Finset.univ.filter fun S : Finset (Fin e × Fin 2) =>
      (1 - tubeTransfer e 2 he S).det = d).card = 0 := Int.ofNat_inj.mp (hoth d hd0 hd1 hd2 hd3)
  exact ((hfc d).trans hz) ▸ hdet d

/-- Exact enumeration of the two sporadic Loewy-length-`4` great cyclic Nakayama algebras over
every field `K`: `N_K(2, 4)` has `45` basic NCRs and no faithful modules of Cartan determinant
`-1`, whereas `N_K(3, 4)` has `412` basic NCRs and has a finite-dimensional faithful non-NCR
module of Cartan determinant `-1`. -/
theorem cyclicNakayama_sporadic_basicNCR_card (K : Type u) [Field K] :
    HasBasicNCRCount K (CyclicNakayamaAlgebra K 2 4) 45 ∧
    HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K 2 4) 1 45 ∧
    HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K 2 4) (-1) 0 ∧
    HasBasicNCRCount K (CyclicNakayamaAlgebra K 3 4) 412 ∧
    HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K 3 4) 1 412 ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M)
      (_ : Module (CyclicNakayamaAlgebra K 3 4) M)
      (_ : IsScalarTower K (CyclicNakayamaAlgebra K 3 4) M) (_ : FiniteDimensional K M),
        IsBasicModule (CyclicNakayamaAlgebra K 3 4) M ∧
        FaithfulSMul (CyclicNakayamaAlgebra K 3 4) M ∧
        HasCartanDet K (Module.End (CyclicNakayamaAlgebra K 3 4) M) (-1) ∧
        ¬ IsNCR (CyclicNakayamaAlgebra K 3 4) M) := by
  classical
  let ST2 := nakSplitStableTube K (e := 2) (h := 3) (by omega) (by omega)
  let ST3 := nakSplitStableTube K (e := 3) (h := 3) (by omega) (by omega)
  rcases tube_twoThree_classify with ⟨h2iff, h2no, h2c⟩
  rcases tube_threeThree_classify with ⟨h3iff, ⟨Sneg, hSneg⟩, h3c⟩
  have h2c' : (Finset.univ.filter fun S : Finset (Fin 2 × Fin 3) =>
      CoParetoAcyclic 2 3 ST2.he S).card = 45 := by convert h2c
  have h2d1 : (Finset.univ.filter fun S : Finset (Fin 2 × Fin 3) =>
      ((stableMeshMatrix 2 3).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
        1).card = 45 := by
    rw [← h2c']; exact congrArg Finset.card (Finset.ext fun S => by
      simp [stableMesh_minor_eq_transfer_det ST2.he S, h2iff S])
  have h2dm : (Finset.univ.filter fun S : Finset (Fin 2 × Fin 3) =>
      ((stableMeshMatrix 2 3).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
        -1).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S _ => by
      rw [stableMesh_minor_eq_transfer_det ST2.he S]; exact h2no S)
  have h3c' : (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
      CoParetoAcyclic 3 3 ST3.he S).card = 412 := by convert h3c
  have h3d1 : (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
      ((stableMeshMatrix 3 3).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
        1).card = 412 := by
    rw [← h3c']; exact congrArg Finset.card (Finset.ext fun S => by
      simp [stableMesh_minor_eq_transfer_det ST3.he S, h3iff S])
  have hm1 : ∃ c : ℕ, 0 < c ∧
      HasBasicFaithfulCartanDetCount K (CyclicNakayamaAlgebra K 3 4) (-1) c :=
    ⟨_, Finset.card_pos.mpr ⟨Sneg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [stableMesh_minor_eq_transfer_det ST3.he Sneg]; exact hSneg⟩⟩,
      ST3.basic_counts.2.2 (-1)⟩
  rcases hm1 with ⟨c, hc, M, i1, i2, i3, i4, i5, hp, _, _⟩
  let j0 : Fin c := ⟨0, hc⟩
  let _ := i1 j0; let _ := i2 j0; let _ := i3 j0; let _ := i4 j0; let _ := i5 j0
  exact ⟨h2c' ▸ ST2.basic_counts.2.1, h2d1 ▸ ST2.basic_counts.2.2 1,
    h2dm ▸ ST2.basic_counts.2.2 (-1), h3c' ▸ ST3.basic_counts.2.1,
    h3d1 ▸ ST3.basic_counts.2.2 1,
    ⟨M j0, i1 j0, i2 j0, i3 j0, i4 j0, i5 j0, (hp j0).1, (hp j0).2.1, (hp j0).2.2, fun hn => by
      have := hasCartanDet_unique (hp j0).2.2 (ST3.basic_counts.1 (M j0) hn).2; omega⟩⟩

/-- Structural theorem for every Brauer tree algebra `B_K(T)` over an arbitrary field `K`:
`B_K(T)` is a finite-dimensional symmetric Frobenius algebra of dimension
`sum_v m_v * deg(v)^2` and Cartan determinant `m * e + 1`. -/
theorem brauerTreeAlgebra_isSymmetric_and_finrank (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype
    FiniteDimensional K (BrauerTreeAlgebra K T) ∧
    Module.finrank K (BrauerTreeAlgebra K T) = ∑ v : T.V, T.vertexMult v * T.degree v ^ 2 ∧
    IsSymmetricAlgebra K (BrauerTreeAlgebra K T) ∧
    HasCartanDet K (BrauerTreeAlgebra K T) ((T.mult : ℤ) * T.numEdges + 1) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let B := BrauerTreeAlgebra K T
  let _ : FiniteDimensional K B := (btFinrank K T).1
  let _ := btTubeAG K T; let _ := btTubeMA K T
  let ST := brauerSplitStableTube K T
  let _ := ST.instAG; let _ := ST.instModK; let _ := ST.instModA
  let _ := ST.instTower; let _ := ST.instFD
  let eObj : ∀ x, btTubeObj K T x ≃ₗ[B] ST.obj x :=
    (brauerSplitStableTube_exists K T).choose_spec.some
  have hcdA : HasCartanDet K B ((T.mult : ℤ) * T.numEdges + 1) := by
    have hidE : ∀ j, IsIdempotentElem (btE K T j) := fun j =>
      (btBVec_mul_e K T (Sum.inl j) j).1 rfl
    rcases btProj_spec K T with ⟨_, hhom, hlocP, hniP, _⟩
    have hmaxP : ∀ j, ∃ M : Submodule B (btProj K T j), IsCoatom M ∧
        Module.finrank K (btProj K T j →ₗ[B] (btProj K T j ⧸ M)) = 1 := fun j => by
      let ej : btProj K T j := ⟨btE K T j, ⟨1, one_mul _⟩⟩
      let s0 : BTStr T := ⟨btD0s T j, []⟩
      have hvnil : btValid T s0 :=
        ⟨(btD0s_spec T).1 j, fun _ _ _ _ hle => absurd hle (by dsimp [s0]; omega)⟩
      let _ := btStrModInst K T s0 hvnil; let _ := btStrMod_tower K T s0 hvnil
      let e0 : btStrSpace K s0 := Pi.single (0 : Fin 1) (1 : K)
      let topL : btProj K T j →ₗ[B] btStrSpace K s0 :=
        { toFun := fun x => x.1 • e0
          map_add' := fun x y => add_smul x.1 y.1 e0
          map_smul' := fun a x => mul_smul a x.1 e0 }
      have hej1 : topL ej 0 = 1 := by
        change (btE K T j • e0) 0 = 1
        have hd0 : btDarts T s0.1 s0.2 (0 : Fin (s0.2.length + 1)).1 = btD0s T j := rfl
        rw [(btStrAct_gen K T s0 hvnil).1 j e0 0, if_pos hd0]; rfl
      have hfin0 : ∀ t : Fin (s0.2.length + 1), t = 0 := fun t =>
        Fin.ext (by have h := t.2; change t.1 < 1 at h; change t.1 = 0; omega)
      have htop_k : ∀ (c : K) (x : btProj K T j), topL (c • x) = c • topL x := fun c x => by
        rw [← algebraMap_smul B c, topL.map_smul, algebraMap_smul]
      have hsurj : Function.Surjective topL := fun v =>
        ⟨v 0 • ej, funext fun t => by
          rw [hfin0 t, htop_k, Pi.smul_apply, hej1, smul_eq_mul, mul_one]⟩
      let M := LinearMap.ker topL
      let qE : (btProj K T j ⧸ M) ≃ₗ[B] btStrSpace K s0 := topL.quotKerEquivOfSurjective hsurj
      have hcoat : IsCoatom M := by
        refine ⟨fun htop => one_ne_zero (α := K) ?_, fun N hMN => ?_⟩
        · have h0 : topL ej = 0 := LinearMap.mem_ker.mp (show ej ∈ M by rw [htop]; trivial)
          exact hej1.symm.trans (congrFun h0 0)
        · refine top_unique fun x _ => ?_
          rcases SetLike.exists_of_lt hMN with ⟨y, hyN, hyM⟩
          have hy0 : topL y 0 ≠ 0 := fun h => hyM (LinearMap.mem_ker.mpr (funext fun t => by
            rw [hfin0 t]; exact h))
          let c : K := topL x 0 * (topL y 0)⁻¹
          have hsub : x - c • y ∈ M := LinearMap.mem_ker.mpr (funext fun t => by
            rw [hfin0 t, map_sub, htop_k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one, sub_self]; rfl)
          rw [show x = (x - c • y) + c • y by abel]
          exact N.add_mem (hMN.le hsub) (by
            rw [← algebraMap_smul B c]; exact N.smul_mem _ hyN)
      have hxe : ∀ x : btProj K T j, x = x.1 • ej := fun x => Subtype.ext (by
        rcases x.2 with ⟨r, hr⟩; have hr' : r * btE K T j = x.1 := hr
        change x.1 = x.1 * btE K T j; rw [← hr', mul_assoc, hidE j])
      let hE : (btProj K T j →ₗ[B] (btProj K T j ⧸ M)) ≃ₗ[K] K :=
        { toFun := fun f => qE (f ej) 0
          invFun := fun c => qE.symm.toLinearMap.comp (c • topL)
          left_inv := fun f => LinearMap.ext fun x => qE.injective (funext fun t => by
            rw [hfin0 t]
            have h1 : qE (f x) = x.1 • qE (f ej) := by
              conv_lhs => rw [hxe x]; rw [map_smul, map_smul]
            have hv : qE (f ej) = qE (f ej) 0 • e0 := funext fun r => by
              rw [hfin0 r]; dsimp only [e0]; rw [Pi.smul_apply, Pi.single_eq_same,
                smul_eq_mul, mul_one]
            change qE (qE.symm (qE (f ej) 0 • topL x)) 0 = qE (f x) 0
            rw [qE.apply_symm_apply, h1]
            conv_rhs => rw [hv, smul_comm]
            rfl)
          right_inv := fun c => by
            change qE (qE.symm (c • topL ej)) 0 = c
            rw [qE.apply_symm_apply, Pi.smul_apply, hej1, smul_eq_mul, mul_one]
          map_add' := fun _ _ => by simp only [map_add, LinearMap.add_apply, Pi.add_apply]
          map_smul' := fun c f => by
            change qE (c • f ej) 0 = c • qE (f ej) 0
            rw [← algebraMap_smul B c, qE.map_smul, algebraMap_smul]; rfl }
      exact ⟨M, hcoat, (LinearEquiv.finrank_eq hE).trans (Module.finrank_self K)⟩
    choose M hM using hmaxP
    refine ⟨T.numEdges, btE K T, M, hidE, fun j => isSplitLocalAlg_isLocalRing (hlocP j),
      fun j => (hM j).1, hniP, fun f hf hlf => ?_, ?_⟩
    · have _ : FiniteDimensional K (leftProjIdeal B f) :=
        Submodule.finiteDimensional_of_le (le_top : (leftProjIdeal B f).restrictScalars K ≤ ⊤)
      rcases ST.decomp (leftProjIdeal B f) with ⟨k, idx, ⟨eF⟩⟩
      have _ : Module.Projective B (leftProjIdeal B f) := by
        let ι : leftProjIdeal B f →ₗ[B] B := (leftProjIdeal B f).subtype
        let π : B →ₗ[B] leftProjIdeal B f :=
          { toFun := fun b => ⟨b * f, ⟨b, rfl⟩⟩
            map_add' := fun a b => Subtype.ext (add_mul a b f)
            map_smul' := fun r b => Subtype.ext (mul_assoc r b f) }
        exact Module.Projective.of_split ι π (LinearMap.ext fun x => Subtype.ext (by
          rcases x.2 with ⟨r, hr⟩; have hr' : r * f = x.1 := hr
          change x.1 * f = x.1; rw [← hr', mul_assoc, hf.eq]))
      have hindF : ∀ (U V : Type u) [AddCommGroup U] [Module B U] [AddCommGroup V] [Module B V],
          Nonempty ((U × V) ≃ₗ[B] leftProjIdeal B f) → Subsingleton U ∨ Subsingleton V := by
        intro U V _ _ _ _ ⟨eq⟩; let _ := hlf
        let p : Module.End B (leftProjIdeal B f) :=
          eq.toLinearMap.comp ((LinearMap.inl B U V).comp
            ((LinearMap.fst B U V).comp eq.symm.toLinearMap))
        let q : Module.End B (leftProjIdeal B f) :=
          eq.toLinearMap.comp ((LinearMap.inr B U V).comp
            ((LinearMap.snd B U V).comp eq.symm.toLinearMap))
        have hpq : p + q = 1 := LinearMap.ext fun z => by
          change eq ((eq.symm z).1, 0) + eq (0, (eq.symm z).2) = z; rw [← map_add]; simp
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one hpq with ⟨u, hu⟩ | ⟨u, hu⟩
        · refine Or.inr ⟨fun v₁ v₂ => ?_⟩
          have h1 := congrArg u.inv (show p (eq (0, v₁)) = p (eq (0, v₂)) by
            change eq ((eq.symm (eq (0, v₁))).1, 0) = eq ((eq.symm (eq (0, v₂))).1, 0); simp)
          change (u.inv * p) _ = (u.inv * p) _ at h1; rw [← hu, u.inv_val] at h1
          exact (Prod.mk.inj (eq.injective h1)).2
        · refine Or.inl ⟨fun u₁ u₂ => ?_⟩
          have h1 := congrArg u.inv (show q (eq (u₁, 0)) = q (eq (u₂, 0)) by
            change eq (0, (eq.symm (eq (u₁, 0))).2) = eq (0, (eq.symm (eq (u₂, 0))).2); simp)
          change (u.inv * q) _ = (u.inv * q) _ at h1; rw [← hu, u.inv_val] at h1
          exact (Prod.mk.inj (eq.injective h1)).1
      rcases k with _ | k'
      · exfalso; have _ := hlf.toNontrivial
        exact one_ne_zero (α := Module.End B (leftProjIdeal B f))
          (LinearMap.ext fun x => eF.injective (funext fun b => Fin.elim0 b))
      · have hk0 : k' = 0 := Classical.byContradiction fun hne => by
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          let sp : (ST.obj (idx 0) × (∀ b : Fin (k'' + 1), ST.obj (idx b.succ))) ≃ₗ[B]
              (∀ b : Fin (k'' + 2), ST.obj (idx b)) :=
            { toFun := fun p => Fin.cons p.1 p.2, invFun := fun g => (g 0, Fin.tail g)
              left_inv := fun _ => by simp, right_inv := fun g => Fin.cons_self_tail g
              map_add' := fun _ _ => funext fun b => Fin.cases rfl (fun _ => rfl) b
              map_smul' := fun _ _ => funext fun b => Fin.cases rfl (fun _ => rfl) b }
          have hntObj : ∀ y, Nontrivial (ST.obj y) := fun y =>
            (subsingleton_or_nontrivial _).resolve_left fun hs => by
              let _ := hs; have _ := (ST.splitLocal y).1
              exact one_ne_zero (α := Module.End B (ST.obj y))
                (LinearMap.ext fun _ => Subsingleton.elim _ _)
          rcases hindF _ _ ⟨sp.trans eF.symm⟩ with hs | hs
          · let _ := hs; rcases hntObj (idx 0) with ⟨u, v, h⟩; exact h (Subsingleton.elim u v)
          · let _ := hs; rcases hntObj (idx (Fin.succ (0 : Fin (k'' + 1)))) with ⟨u, v, h⟩
            have h0 := congrFun (Subsingleton.elim
              (Pi.single (0 : Fin (k'' + 1)) u : ∀ b : Fin (k'' + 1), ST.obj (idx b.succ))
              (Pi.single (0 : Fin (k'' + 1)) v)) (0 : Fin (k'' + 1))
            simp only [Pi.single_eq_same] at h0; exact h h0
        subst hk0
        let e1 : leftProjIdeal B f ≃ₗ[B] ST.obj (idx 0) :=
          { toFun := fun x => eF x 0
            invFun := fun v => eF.symm fun b => (Fin.eq_zero b).symm ▸ v
            left_inv := fun x => by
              dsimp only; refine Eq.trans ?_ (eF.symm_apply_apply x)
              exact congrArg eF.symm (funext fun b => by cases Fin.eq_zero b; rfl)
            right_inv := fun v => by
              change (eF (eF.symm _)) 0 = v; rw [eF.apply_symm_apply]
            map_add' := fun x y => by change eF (x + y) 0 = _; rw [map_add]; rfl
            map_smul' := fun r x => by change eF (r • x) 0 = _; rw [eF.map_smul]; rfl }
        have hx0 : ∃ z, idx 0 = z := ⟨idx 0, rfl⟩
        rcases hx0 with ⟨j | ⟨i, l⟩, hx⟩
        · exact ⟨j, ⟨(hx ▸ e1).trans (eObj (Sum.inl j)).symm⟩⟩
        · exfalso
          let s := btW T i l; have hs := (btW_spec T).2.1 i l
          let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
          let e2 : leftProjIdeal B f ≃ₗ[B] btStrSpace K s :=
            (hx ▸ e1).trans (eObj (Sum.inr (i, l))).symm
          have _ : Module.Projective B (btStrSpace K s) := Module.Projective.of_equiv e2
          rcases btOmega_cover K T s hs with ⟨_, kΩ, pk, _, πs, _, hπs, _⟩
          rcases Module.projective_lifting_property πs LinearMap.id hπs with ⟨sec, hsec⟩
          have hsum_id : (∑ r : Fin kΩ,
              πs.comp ((LinearMap.single B (fun r' => btProj K T (pk r')) r).comp
                ((LinearMap.proj r).comp sec))) = LinearMap.id := LinearMap.ext fun z => by
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, ← map_sum]
            refine (congrArg πs ?_).trans (LinearMap.congr_fun hsec z)
            ext r'; simp [LinearMap.single_apply]
          have hlocS := isSplitLocalAlg_isLocalRing ((btStr_splitLocal_noniso K T).1 s hs)
          have hex_u : ∃ r : Fin kΩ, IsUnit (πs.comp
              ((LinearMap.single B (fun r' => btProj K T (pk r')) r).comp
                ((LinearMap.proj r).comp sec)) : Module.End B (btStrSpace K s)) := by
            by_contra hall; simp only [not_exists] at hall
            have hns : ∀ F : Finset (Fin kΩ), ¬ IsUnit (∑ r ∈ F,
                (πs.comp ((LinearMap.single B (fun r' => btProj K T (pk r')) r).comp
                  ((LinearMap.proj r).comp sec)) : Module.End B (btStrSpace K s))) := by
              intro F; refine Finset.induction_on F not_isUnit_zero fun r F hr ih => by
                rw [Finset.sum_insert hr]; exact not_isUnit_add_of_local hlocS (hall r) ih
            exact hns Finset.univ (hsum_id.symm ▸ isUnit_one)
          rcases hex_u with ⟨r, u, hu⟩
          let retP : btProj K T (pk r) →ₗ[B] btStrSpace K s :=
            u.inv.comp (πs.comp (LinearMap.single B (fun r' => btProj K T (pk r')) r))
          let secP : btStrSpace K s →ₗ[B] btProj K T (pk r) := (LinearMap.proj r).comp sec
          have hrs : retP.comp secP = LinearMap.id := by
            have h1 : (u.inv : Module.End B (btStrSpace K s)) *
                (πs.comp ((LinearMap.single B (fun r' => btProj K T (pk r')) r).comp
                  ((LinearMap.proj r).comp sec))) = 1 := by rw [← hu, u.inv_val]
            exact h1
          rcases btIso_of_retract hlocS (isSplitLocalAlg_isLocalRing (hlocP (pk r)))
            secP retP hrs with ⟨eqSP⟩
          cases ST.noniso (Sum.inr (i, l)) (Sum.inl (pk r))
            ⟨(eObj (Sum.inr (i, l))).symm.trans (eqSP.trans (eObj (Sum.inl (pk r))))⟩
    · rw [← btCartan_det T]
      refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (btEdgeEquiv T) _)
      congr 1; ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply]
      change (((Module.finrank K (btProj K T i →ₗ[B] btProj K T j) /
        Module.finrank K (btProj K T i →ₗ[B] (btProj K T i ⧸ M i)) : ℕ) : ℤ)) = _
      rw [(hM i).2, Nat.div_one, hhom i j, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rfl
      · exact Nat.cast_zero
  exact ⟨(btFinrank K T).1, (btFinrank K T).2, ⟨btTrace K T, (btTrace_spec K T).1,
    (btTrace_spec K T).2⟩, hcdA⟩

/-- One-way implication `NCR -> PNCR` for every Brauer tree algebra `B_K(T)` over an arbitrary
field `K`: every finite-dimensional NCR of `B_K(T)` has Cartan determinant `+1`. -/
theorem brauerTreeAlgebra_ncr_imp_pncr (K : Type u) [Field K] (T : BrauerTree)
    (M : Type u) [AddCommGroup M] [Module K M] [Module (BrauerTreeAlgebra K T) M]
    [IsScalarTower K (BrauerTreeAlgebra K T) M] [FiniteDimensional K M] :
    IsNCR (BrauerTreeAlgebra K T) M → IsPNCR K (BrauerTreeAlgebra K T) M :=
  (brauerSplitStableTube K T).basic_counts.1 M

/-- Complete classification of great Brauer tree algebras over an arbitrary field `K`: across all
finite Brauer trees `T`, `B_K(T)` is great if and only if `T` has `1` edge (arbitrary multiplicity
`m >= 1`), `2` edges with multiplicity `1`, or `3` edges with multiplicity `1`. -/
theorem brauerTreeAlgebra_isGreatAlgebra_iff (K : Type u) [Field K] (T : BrauerTree) :
    IsGreatAlgebra K (BrauerTreeAlgebra K T) ↔
      T.numEdges = 1 ∨ (T.numEdges = 2 ∧ T.mult = 1) ∨ (T.numEdges = 3 ∧ T.mult = 1) := by
  let ST := brauerSplitStableTube K T
  rw [ST.isGreatAlgebra_classification]
  have he := ST.he; have hm := T.mult_pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h1 | h2 | ⟨h2, h3⟩ | ⟨h3, h3'⟩
    · exact Or.inl h1
    · rcases eq_or_lt_of_le (show 1 ≤ T.numEdges by omega) with h1 | h2'
      · exact Or.inl h1.symm
      · have he2 : T.numEdges = 2 := by nlinarith
        have hm1 : T.mult = 1 := by nlinarith
        exact Or.inr (Or.inl ⟨he2, hm1⟩)
    · exfalso; rw [h2] at h3; omega
    · exact Or.inr (Or.inr ⟨h3, by rw [h3] at h3'; omega⟩)
  · rcases h with h1 | ⟨h2, hm1⟩ | ⟨h3, hm1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by rw [h2, hm1]))
    · exact Or.inr (Or.inr (Or.inr ⟨h3, by rw [h3, hm1]⟩))

/-- Complete classification of unimodularly great Brauer tree algebras over an arbitrary field `K`:
`B_K(T)` is unimodularly great if and only if `T` has `1` edge (arbitrary multiplicity `m >= 1`) or
`2` edges with multiplicity `1`. -/
theorem brauerTreeAlgebra_isUnimodularGreatAlgebra_iff (K : Type u) [Field K] (T : BrauerTree) :
    IsUnimodularGreatAlgebra K (BrauerTreeAlgebra K T) ↔
      T.numEdges = 1 ∨ (T.numEdges = 2 ∧ T.mult = 1) := by
  let ST := brauerSplitStableTube K T
  rw [ST.isUnimodularGreatAlgebra_classification]
  have he := ST.he; have hm := T.mult_pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h1 | h2 | ⟨h2, h3⟩
    · exact Or.inl h1
    · rcases eq_or_lt_of_le (show 1 ≤ T.numEdges by omega) with h1 | h2'
      · exact Or.inl h1.symm
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · exfalso; rw [h2] at h3; omega
  · rcases h with h1 | ⟨h2, hm1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by rw [h2, hm1]))

/-- Sign-sensitive greatness of every `3`-edge multiplicity-`1` Brauer tree algebra (`412` basic
NCRs = `412` basic PNCRs, not unimodularly great due to Cartan determinant `-1`), together with
complete derived invariance of basic NCR counts and Cartan-determinant spectra in `(e, m)`. -/
theorem brauerTreeAlgebra_three_edges_mult_one (K : Type u) [Field K] :
    (∀ T : BrauerTree, T.numEdges = 3 → T.mult = 1 →
      IsGreatAlgebra K (BrauerTreeAlgebra K T) ∧
      ¬ IsUnimodularGreatAlgebra K (BrauerTreeAlgebra K T) ∧
      HasBasicNCRCount K (BrauerTreeAlgebra K T) 412 ∧
      HasBasicFaithfulCartanDetCount K (BrauerTreeAlgebra K T) 1 412 ∧
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M)
        (_ : Module (BrauerTreeAlgebra K T) M)
        (_ : IsScalarTower K (BrauerTreeAlgebra K T) M) (_ : FiniteDimensional K M),
          FaithfulSMul (BrauerTreeAlgebra K T) M ∧
          HasCartanDet K (Module.End (BrauerTreeAlgebra K T) M) (-1) ∧
          ¬ IsNCR (BrauerTreeAlgebra K T) M) ∧
    (∀ (T₁ T₂ : BrauerTree), T₁.numEdges = T₂.numEdges → T₁.mult = T₂.mult →
      (∀ c : ℕ, HasBasicNCRCount K (BrauerTreeAlgebra K T₁) c ↔
        HasBasicNCRCount K (BrauerTreeAlgebra K T₂) c) ∧
      (∀ (d : ℤ) (c : ℕ), HasBasicFaithfulCartanDetCount K (BrauerTreeAlgebra K T₁) d c ↔
        HasBasicFaithfulCartanDetCount K (BrauerTreeAlgebra K T₂) d c)) := by
  classical
  refine ⟨fun T he3 hm1 => ?_, fun T₁ T₂ he hm => ?_⟩
  · have hg : IsGreatAlgebra K (BrauerTreeAlgebra K T) :=
      (brauerTreeAlgebra_isGreatAlgebra_iff K T).mpr (Or.inr (Or.inr ⟨he3, hm1⟩))
    have hnu : ¬ IsUnimodularGreatAlgebra K (BrauerTreeAlgebra K T) := by
      rw [brauerTreeAlgebra_isUnimodularGreatAlgebra_iff]; omega
    let ST := brauerSplitStableTube K T
    have hh3 : T.mult * T.numEdges = 3 := by rw [he3, hm1]
    have hbc := ST.basic_counts
    rcases tube_threeThree_classify with ⟨h3iff, ⟨Sneg, hSneg⟩, h3c⟩
    have hc_eq : (Finset.univ.filter fun S : Finset (Fin T.numEdges × Fin (T.mult * T.numEdges)) =>
        CoParetoAcyclic T.numEdges (T.mult * T.numEdges) ST.he S).card = 412 :=
      (show ∀ (a b : ℕ) (_ : a = 3) (_ : b = 3) (ha' : 0 < a),
          (Finset.univ.filter fun S : Finset (Fin a × Fin b) =>
            CoParetoAcyclic a b ha' S).card = 412 from by
        rintro _ _ rfl rfl _; exact h3c) T.numEdges (T.mult * T.numEdges) he3 hh3 ST.he
    have hd_eq : (Finset.univ.filter fun S : Finset (Fin T.numEdges × Fin (T.mult * T.numEdges)) =>
        ((stableMeshMatrix T.numEdges (T.mult * T.numEdges)).submatrix
          (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = 1).card = 412 := by
      have : ∀ (a b : ℕ) (ha : a = 3) (hb : b = 3) (ha' : 0 < a),
          (Finset.univ.filter fun S : Finset (Fin a × Fin b) =>
            ((stableMeshMatrix a b).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
              1).card = 412 := by
        rintro _ _ rfl rfl ha'
        rw [← show (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
            CoParetoAcyclic 3 3 (by omega) S).card = 412 by convert h3c]
        exact congrArg Finset.card (Finset.ext fun S => by
          simp [stableMesh_minor_eq_transfer_det ha' S, h3iff S])
      exact this _ _ he3 hh3 ST.he
    have hm_pos : 0 < (Finset.univ.filter
        fun S : Finset (Fin T.numEdges × Fin (T.mult * T.numEdges)) =>
          ((stableMeshMatrix T.numEdges (T.mult * T.numEdges)).submatrix
            (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = -1).card := by
      have : ∀ (a b : ℕ) (ha : a = 3) (hb : b = 3) (ha' : 0 < a),
          0 < (Finset.univ.filter fun S : Finset (Fin a × Fin b) =>
            ((stableMeshMatrix a b).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
              -1).card := by
        rintro _ _ rfl rfl ha'
        exact Finset.card_pos.mpr ⟨Sneg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [stableMesh_minor_eq_transfer_det ha' Sneg]; exact hSneg⟩⟩
      exact this _ _ he3 hh3 ST.he
    rcases hbc.2.2 (-1) with ⟨M, i1, i2, i3, i4, i5, hp, _, _⟩
    let j0 : Fin _ := ⟨0, hm_pos⟩
    let _ := i1 j0; let _ := i2 j0; let _ := i3 j0; let _ := i4 j0; let _ := i5 j0
    exact ⟨hg, hnu, hc_eq ▸ hbc.2.1, hd_eq ▸ hbc.2.2 1,
      ⟨M j0, i1 j0, i2 j0, i3 j0, i4 j0, i5 j0, (hp j0).2.1, (hp j0).2.2, fun hn => by
        have := hasCartanDet_unique (hp j0).2.2 (hbc.1 (M j0) hn).2; omega⟩⟩
  · let ST1 := brauerSplitStableTube K T₁
    let ST2 := brauerSplitStableTube K T₂
    have hh : T₁.mult * T₁.numEdges = T₂.mult * T₂.numEdges := by rw [he, hm]
    have hceq :
      (Finset.univ.filter fun S : Finset (Fin T₁.numEdges × Fin (T₁.mult * T₁.numEdges)) =>
        CoParetoAcyclic T₁.numEdges (T₁.mult * T₁.numEdges) ST1.he S).card =
      (Finset.univ.filter fun S : Finset (Fin T₂.numEdges × Fin (T₂.mult * T₂.numEdges)) =>
        CoParetoAcyclic T₂.numEdges (T₂.mult * T₂.numEdges) ST2.he S).card := by
      have : ∀ (a₁ a₂ b₁ b₂ : ℕ), a₁ = a₂ → b₁ = b₂ → ∀ (h₁ : 0 < a₁) (h₂ : 0 < a₂),
          (Finset.univ.filter fun S : Finset (Fin a₁ × Fin b₁) =>
            CoParetoAcyclic a₁ b₁ h₁ S).card =
          (Finset.univ.filter fun S : Finset (Fin a₂ × Fin b₂) =>
            CoParetoAcyclic a₂ b₂ h₂ S).card :=
        by rintro _ _ _ _ rfl rfl _ _; rfl
      exact this _ _ _ _ he hh ST1.he ST2.he
    have hdeq : ∀ d : ℤ,
        (Finset.univ.filter fun S : Finset (Fin T₁.numEdges × Fin (T₁.mult * T₁.numEdges)) =>
          ((stableMeshMatrix T₁.numEdges (T₁.mult * T₁.numEdges)).submatrix
            (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = d).card =
        (Finset.univ.filter fun S : Finset (Fin T₂.numEdges × Fin (T₂.mult * T₂.numEdges)) =>
          ((stableMeshMatrix T₂.numEdges (T₂.mult * T₂.numEdges)).submatrix
            (Subtype.val : {u // u ∉ S} → _) Subtype.val).det = d).card := fun d => by
      have : ∀ (a₁ a₂ b₁ b₂ : ℕ), a₁ = a₂ → b₁ = b₂ →
          (Finset.univ.filter fun S : Finset (Fin a₁ × Fin b₁) =>
            ((stableMeshMatrix a₁ b₁).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
              d).card =
          (Finset.univ.filter fun S : Finset (Fin a₂ × Fin b₂) =>
            ((stableMeshMatrix a₂ b₂).submatrix (Subtype.val : {u // u ∉ S} → _) Subtype.val).det =
              d).card := by rintro _ _ _ _ rfl rfl; rfl
      exact this _ _ _ _ he hh
    exact ⟨fun c =>
        ⟨fun h => (hasBasicNCRCount_unique h ST1.basic_counts.2.1).trans hceq ▸
            ST2.basic_counts.2.1,
          fun h => (hasBasicNCRCount_unique h ST2.basic_counts.2.1).trans hceq.symm ▸
            ST1.basic_counts.2.1⟩,
      fun d c =>
        ⟨fun h => (hasBasicFaithfulCartanDetCount_unique h (ST1.basic_counts.2.2 d)).trans
            (hdeq d) ▸ ST2.basic_counts.2.2 d,
          fun h => (hasBasicFaithfulCartanDetCount_unique h (ST2.basic_counts.2.2 d)).trans
            (hdeq d).symm ▸ ST1.basic_counts.2.2 d⟩⟩

/-- Explicit `K`-algebra isomorphism between the star Brauer tree algebra with `e >= 1` edges and
central exceptional vertex of multiplicity `m >= 1` and the symmetric cyclic Nakayama algebra
`CyclicNakayamaAlgebra K e (m * e + 1)` of dimension `m * e ^ 2 + e`. -/
theorem brauerStar_algEquiv_cyclicNakayama (K : Type u) [Field K] (e m : ℕ)
    (he : 0 < e) (hm : 0 < m) :
    ∃ T : BrauerTree, T.numEdges = e ∧ T.mult = m ∧ T.degree T.vStar = e ∧
      Module.finrank K (BrauerTreeAlgebra K T) = m * e ^ 2 + e ∧
      Nonempty (BrauerTreeAlgebra K T ≃ₐ[K] CyclicNakayamaAlgebra K e (m * e + 1)) := by
  let T := brauerStar e m he hm
  let eq := (brauerStarAlgEquiv_nonempty K he hm).some
  have hec : T.numEdges = e := by
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    change Fintype.card T.Edge = e; rw [← Fintype.card_fin e]; symm
    refine Fintype.card_congr
      { toFun := fun i => ⟨s((0 : Fin (e + 1)), i.succ), Or.inl ⟨rfl, Nat.succ_pos i.1⟩⟩
        invFun := fun ed =>
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          if ed.1.out.1.1 = 0 then
            ⟨ed.1.out.2.1 - 1, by rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
          else ⟨ed.1.out.1.1 - 1, by rcases hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩
        left_inv := fun i => Fin.ext (by
          let z : Sym2 (Fin (e + 1)) := s(0, i.succ)
          have ho : (z.out.1 = 0 ∧ z.out.2 = i.succ) ∨ (z.out.1 = i.succ ∧ z.out.2 = 0) :=
            Sym2.eq_iff.mp (show s(z.out.1, z.out.2) = s(0, i.succ) from Quot.out_eq z)
          dsimp only; split_ifs with ha <;> dsimp only
          · rcases ho with ⟨_, h2⟩ | ⟨h1, _⟩
            · change z.out.2.1 - 1 = i.1; simp [h2]
            · change z.out.1.1 = 0 at ha; simp [h1] at ha
          · rcases ho with ⟨h1, _⟩ | ⟨h1, _⟩
            · change ¬ z.out.1.1 = 0 at ha; simp [h1] at ha
            · change z.out.1.1 - 1 = i.1; simp [h1])
        right_inv := fun ed => Subtype.ext (by
          dsimp only
          have hout : s(ed.1.out.1, ed.1.out.2) = ed.1 := Quot.out_eq ed.1
          have hadj : (brauerStarGraph e).Adj ed.1.out.1 ed.1.out.2 :=
            (brauerStarGraph e).mem_edgeSet.mp (hout.symm ▸ ed.2)
          rcases hadj with ⟨ha, _⟩ | ⟨hb, _⟩
          · rw [if_pos ha, show (⟨ed.1.out.2.1 - 1, _⟩ : Fin e).succ = ed.1.out.2 from
                Fin.ext (by dsimp; omega),
              ← show ed.1.out.1 = (0 : Fin (e + 1)) from Fin.ext ha, hout]
          · rw [if_neg (by omega : ¬ ed.1.out.1.1 = 0),
              show (⟨ed.1.out.1.1 - 1, _⟩ : Fin e).succ = ed.1.out.1 from
                Fin.ext (by dsimp; omega),
              ← show ed.1.out.2 = (0 : Fin (e + 1)) from Fin.ext hb, Sym2.eq_swap, hout]) }
  have hd0 : T.degree T.vStar = e :=
    (@Fintype.card_congr (Fin e) { w : T.V // T.tree.Adj T.vStar w }
      inferInstance (@Subtype.fintype T.V _ (T.instDecidableRel _) T.instFintype)
      { toFun := fun i => ⟨i.succ, Or.inl ⟨rfl, Nat.succ_pos _⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨w.1 - 1, by rcases hw with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
        left_inv := fun _ => Fin.ext (by simp)
        right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.ext (by
          rcases hw with ⟨_, h⟩ | ⟨_, h⟩
          · dsimp; omega
          · exact absurd h (Nat.lt_irrefl 0))) }).symm.trans (Fintype.card_fin e)
  have hfr : Module.finrank K (BrauerTreeAlgebra K T) = m * e ^ 2 + e := by
    let L := m * e + 1
    rcases nakAlgebra_span_and_indep K (L := L) he (Nat.succ_pos _) with ⟨hsp, hind⟩
    let eqP := finProdFinEquiv (m := e) (n := L)
    let v : Fin (e * L) → CyclicNakayamaAlgebra K e L :=
      fun p => nakPath K e L (eqP.symm p).2.1 (eqP.symm p).1
    have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun g hg p => by
      have h0 : (∑ i : Fin e, ∑ k : Fin L, g (eqP (i, k)) • nakPath K e L k.1 i) = 0 := by
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv eqP _ (fun q => g q • v q) fun p => by
          dsimp only [v]; rw [eqP.symm_apply_apply]).trans hg
      simpa using congrFun (congrFun (hind _ h0) (eqP.symm p).1) (eqP.symm p).2
    have htop : Submodule.span K (Set.range v) = ⊤ := Submodule.eq_top_iff'.mpr fun a => by
      rcases hsp a with ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨eqP (i, k), by simp [v]⟩)
    rw [LinearEquiv.finrank_eq eq.toLinearEquiv,
      Module.finrank_eq_card_basis (Module.Basis.mk hli htop.ge), Fintype.card_fin]
    dsimp [L]; ring1
  exact ⟨T, hec, rfl, hd0, hfr, ⟨eq⟩⟩

/-- Sharp vector-space dimension thresholds for greatness of Brauer tree algebras over every field
`K`: every Brauer tree algebra of dimension `<= 6` is great and unimodularly great (sharp at
dimension `7` via the `2`-edge, multiplicity-`2` linear Brauer tree), and every multiplicity-`1`
Brauer tree algebra of dimension `<= 13` is great (sharp at dimension `14` via the `4`-edge,
multiplicity-`1` linear Brauer tree). -/
theorem brauerTreeAlgebra_sharp_finrank_thresholds (K : Type u) [Field K] :
    (∀ T : BrauerTree, Module.finrank K (BrauerTreeAlgebra K T) ≤ 6 →
      IsGreatAlgebra K (BrauerTreeAlgebra K T) ∧
      IsUnimodularGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∀ T : BrauerTree, T.mult = 1 → Module.finrank K (BrauerTreeAlgebra K T) ≤ 13 →
      IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 2 ∧ T.mult = 2 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 7 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 4 ∧ T.mult = 1 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 14 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) := by
  refine ⟨fun T h6 => ?_, fun T hm1 h13 => ?_, ?_, ?_⟩
  · have he := (brauerSplitStableTube K T).he; have hm := T.mult_pos
    have hcase : T.numEdges = 1 ∨ (T.numEdges = 2 ∧ T.mult = 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ T.numEdges by omega) with h1 | h2
      · exact Or.inl h1.symm
      · have hlb := (brauerTreeAlgebra_finrank_ge K T h2).trans h6
        exact Or.inr ⟨by omega, by omega⟩
    exact ⟨(brauerTreeAlgebra_isGreatAlgebra_iff K T).mpr (hcase.imp id Or.inl),
      (brauerTreeAlgebra_isUnimodularGreatAlgebra_iff K T).mpr hcase⟩
  · have he := (brauerSplitStableTube K T).he
    refine (brauerTreeAlgebra_isGreatAlgebra_iff K T).mpr ?_
    rcases eq_or_lt_of_le (show 1 ≤ T.numEdges by omega) with h1 | h2
    · exact Or.inl h1.symm
    · have hlb := (brauerTreeAlgebra_finrank_ge K T h2).trans h13; rw [hm1] at hlb
      exact Or.inr ((show T.numEdges = 2 ∨ T.numEdges = 3 by omega).imp
        (fun h => ⟨h, hm1⟩) (fun h => ⟨h, hm1⟩))
  · rcases brauerLine_spec K (e := 2) (m := 2) (by omega) (by omega) with ⟨he, hm, hfr⟩
    exact ⟨_, he, hm, hfr, fun hg => by
      have := (brauerTreeAlgebra_isGreatAlgebra_iff K _).mp hg; omega⟩
  · rcases brauerLine_spec K (e := 4) (m := 1) (by omega) (by omega) with ⟨he, hm, hfr⟩
    exact ⟨_, he, hm, hfr, fun hg => by
      have := (brauerTreeAlgebra_isGreatAlgebra_iff K _).mp hg; omega⟩

/-- Negative resolution of Question 2 of MathOverflow 345357 over every field `K` (both in general
and restricted to multiplicity `1`), witnessed explicitly by the `7`-dimensional `(2, 2)` linear
Brauer tree algebra, the `10`-dimensional `(2, 2)` star Brauer tree algebra, the `14`-dimensional
multiplicity-`1` `(4, 1)` linear Brauer tree algebra, and the `20`-dimensional multiplicity-`1`
`(4, 1)` star Brauer tree algebra. -/
theorem mathoverflow_345357 (K : Type u) [Field K] :
    (¬ ∀ T : BrauerTree, IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (¬ ∀ T : BrauerTree, T.mult = 1 → IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 2 ∧ T.mult = 2 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 7 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 2 ∧ T.mult = 2 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 10 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 4 ∧ T.mult = 1 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 14 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) ∧
    (∃ T : BrauerTree, T.numEdges = 4 ∧ T.mult = 1 ∧
      Module.finrank K (BrauerTreeAlgebra K T) = 20 ∧
      ¬ IsGreatAlgebra K (BrauerTreeAlgebra K T)) := by
  rcases brauerTreeAlgebra_sharp_finrank_thresholds K with
    ⟨_, _, ⟨Tl2, hel2, hml2, hfl2, hnl2⟩, ⟨Tl4, hel4, hml4, hfl4, hnl4⟩⟩
  rcases brauerStar_spec K (e := 2) (m := 2) (by omega) (by omega) with ⟨hes2, hms2, hfs2⟩
  rcases brauerStar_spec K (e := 4) (m := 1) (by omega) (by omega) with ⟨hes4, hms4, hfs4⟩
  have hns2 : ¬ IsGreatAlgebra K (BrauerTreeAlgebra K (brauerStar 2 2 (by omega) (by omega))) :=
    fun hg => by have := (brauerTreeAlgebra_isGreatAlgebra_iff K _).mp hg; omega
  have hns4 : ¬ IsGreatAlgebra K (BrauerTreeAlgebra K (brauerStar 4 1 (by omega) (by omega))) :=
    fun hg => by have := (brauerTreeAlgebra_isGreatAlgebra_iff K _).mp hg; omega
  exact ⟨fun h => hnl2 (h Tl2), fun h => hnl4 (h Tl4 hml4),
    ⟨Tl2, hel2, hml2, hfl2, hnl2⟩, ⟨_, hes2, hms2, hfs2, hns2⟩,
    ⟨Tl4, hel4, hml4, hfl4, hnl4⟩, ⟨_, hes4, hms4, hfs4, hns4⟩⟩

end Mathoverflow345357
