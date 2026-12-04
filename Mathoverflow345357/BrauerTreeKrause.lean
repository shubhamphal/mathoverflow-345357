module

public import Mathoverflow345357.BrauerTreeStructure

/-!
# Krause string order, Auslander-Reiten meshes, and Heller syzygy

Supporting module for `Mathoverflow345357` (MathOverflow 345357, asked by Mare on
November 6, 2019). Establishes the Krause string order, split-local endomorphism rings,
pairwise non-isomorphism, canonical Auslander-Reiten mesh morphisms, closed-form radical
factorization, and Heller syzygy identification for Brauer tree string modules
(Section 7D).
-/

@[expose] public section

namespace Mathoverflow345357

universe u

/-! ### 7D. Krause string order, Heller syzygy, AR meshes, and `brauerSplitStableTube` -/

private def btLeftLe : List Bool → List Bool → Prop
  | [], [] => True
  | [], false :: _ => True
  | [], true :: _ => False
  | true :: _, [] => True
  | false :: _, [] => False
  | true :: _, false :: _ => True
  | false :: _, true :: _ => False
  | false :: xs, false :: ys => btLeftLe xs ys
  | true :: xs, true :: ys => btLeftLe xs ys

private lemma btLeftLe_order :
    (∀ a, btLeftLe a a) ∧
    (∀ {a b}, btLeftLe a b → btLeftLe b a → a = b) ∧
    (∀ {a b c}, btLeftLe a b → btLeftLe b c → btLeftLe a c) ∧
    (∀ a b, btLeftLe a b ∨ btLeftLe b a) := by
  have hr : ∀ a, btLeftLe a a := fun a => by
    induction a with | nil => trivial | cons x a ih => cases x <;> exact ih
  have ha : ∀ a b, btLeftLe a b → btLeftLe b a → a = b := by
    intro a; induction a with
    | nil => intro b h1 h2; cases b with | nil => rfl | cons y _ =>
      cases y
      · exact False.elim h2
      · exact False.elim h1
    | cons x a ih =>
      intro b h1 h2; cases b with
      | nil =>
        cases x
        · exact False.elim h1
        · exact False.elim h2
      | cons y b =>
        cases x <;> cases y
        · exact congrArg (false :: ·) (ih b h1 h2)
        · exact False.elim h1
        · exact False.elim h2
        · exact congrArg (true :: ·) (ih b h1 h2)
  have ht : ∀ a b c, btLeftLe a b → btLeftLe b c → btLeftLe a c := by
    intro a; induction a with
    | nil =>
      intro b c h1 h2
      cases b with
      | nil => exact h2
      | cons y b =>
        cases y
        · cases c with
          | nil => exact False.elim h2
          | cons z c => cases z with | false => trivial | true => exact False.elim h2
        · exact False.elim h1
    | cons x a ih =>
      intro b c h1 h2
      cases b with
      | nil =>
        cases x
        · exact False.elim h1
        · cases c with
          | nil => trivial
          | cons z c => cases z with | false => trivial | true => exact False.elim h2
      | cons y b =>
        cases c with
        | nil =>
          cases x <;> cases y
          · exact False.elim h2
          · exact False.elim h1
          · trivial
          · exact h2
        | cons z c =>
          cases x <;> cases y <;> cases z
          · exact ih b c h1 h2
          · exact False.elim h2
          · exact False.elim h1
          · exact False.elim h1
          · trivial
          · exact False.elim h2
          · trivial
          · exact ih b c h1 h2
  have htot : ∀ a b, btLeftLe a b ∨ btLeftLe b a := by
    intro a; induction a with
    | nil => intro b; cases b with | nil => exact Or.inl trivial | cons y _ =>
      cases y <;> simp [btLeftLe]
    | cons x a ih =>
      intro b; cases b with
      | nil => cases x <;> simp [btLeftLe]
      | cons y b =>
        cases x <;> cases y <;> first | exact Or.inl trivial | exact Or.inr trivial | exact ih b
  exact ⟨hr, fun h1 h2 => ha _ _ h1 h2, fun h1 h2 => ht _ _ _ h1 h2, htot⟩

private def btRightLe (a b : List Bool) : Prop := btLeftLe (a.map Bool.not) (b.map Bool.not)
private def btRightLt (a b : List Bool) : Prop := btRightLe a b ∧ ¬ btRightLe b a
private def btLArm (bs : List Bool) (p : ℕ) : List Bool := (bs.take p).reverse
private def btRArm (bs : List Bool) (p : ℕ) : List Bool := bs.drop p

/-- Left `BrauerTreeAlgebra K T`-module instance on a valid string space. -/
noncomputable abbrev btStrModInst (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) : Module (BrauerTreeAlgebra K T) (btStrSpace K s) :=
  Module.compHom (btStrSpace K s) (btStrActHom K T s hs).toRingHom

lemma btStrMod_tower (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) :
    let _ := btStrModInst K T s hs
    IsScalarTower K (BrauerTreeAlgebra K T) (btStrSpace K s) := by
  let _ := btStrModInst K T s hs
  refine IsScalarTower.of_algebraMap_smul fun c v => ?_
  change btStrActHom K T s hs (algebraMap K _ c) v = c • v
  rw [AlgHom.commutes]; rfl

lemma btStrAct_gen (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) :
    let _ := T.instDecidableEq; let _ := btStrModInst K T s hs
    (∀ (j : Fin T.numEdges) (v : btStrSpace K s) (p : Fin (s.2.length + 1)),
      (btE K T j • v) p = if btDarts T s.1 s.2 p.1 = btD0s T j then v p else 0) ∧
    (∀ (d : T.tree.Dart) (v : btStrSpace K s) (q : Fin (s.2.length + 1)),
      btColor T d.fst = false →
      (btA K T d • v) q =
        if hq : 0 < q.1 then
          if s.2[q.1 - 1]'(by omega) = false ∧ d = btDarts T s.1 s.2 q.1 then
            v ⟨q.1 - 1, by omega⟩ else 0
        else 0) ∧
    (∀ (d : T.tree.Dart) (v : btStrSpace K s) (q : Fin (s.2.length + 1)),
      btColor T d.fst = true →
      (btA K T d • v) q =
        if hq : q.1 < s.2.length then
          if s.2[q.1]'hq = true ∧ d = (btDarts T s.1 s.2 q.1).symm then
            v ⟨q.1 + 1, by omega⟩ else 0
        else 0) ∧
    (∀ {Y : Type u} [AddCommGroup Y] [Module K Y] [Module (BrauerTreeAlgebra K T) Y]
        [IsScalarTower K (BrauerTreeAlgebra K T) Y] (f : btStrSpace K s →ₗ[K] Y),
      ((∀ (j : Fin T.numEdges) v, f (btE K T j • v) = btE K T j • f v) ∧
       (∀ (d : T.tree.Dart) v, f (btA K T d • v) = btA K T d • f v)) →
      ∃ g : btStrSpace K s →ₗ[BrauerTreeAlgebra K T] Y, ∀ v, g v = f v) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btStrModInst K T s hs
  have hcol_p : ∀ p : Fin (s.2.length + 1), btColor T (btDarts T s.1 s.2 p.1).fst = false :=
    fun p => ((btDarts_basic T).1 _ _ _).trans hs.1
  have hedge_iff : ∀ p : Fin (s.2.length + 1), ∀ j : Fin T.numEdges,
      (btDarts T s.1 s.2 p.1).edge = (btEdgeEquiv T j).1 ↔ btDarts T s.1 s.2 p.1 = btD0s T j :=
    fun p j => ⟨fun he => by
      have : btDIdx T (btDarts T s.1 s.2 p.1) = j :=
        (btEdgeEquiv T).injective (by simpa [btDIdx] using Subtype.ext he)
      rw [← this]; exact ((btDIdx_spec T _).2.2.2 (hcol_p p)).symm,
      fun hd => by
        rw [hd]
        have h1 : btDIdx T (btD0s T j) = j := (btDIdx_spec T (btD0s T j)).2.1 j
        exact (congrArg Subtype.val ((btEdgeEquiv T).apply_symm_apply _)).symm.trans
          (congrArg (fun r => (btEdgeEquiv T r).1) h1)⟩
  rcases (btStrActHom_exists K T s hs).choose_spec with ⟨hE0, hAf, hAt⟩
  have hE : ∀ j (v : btStrSpace K s) (p : Fin (s.2.length + 1)),
      (btE K T j • v) p = if btDarts T s.1 s.2 p.1 = btD0s T j then v p else 0 :=
    fun j v p => (hE0 (btEdgeEquiv T j) v p).trans (by simp only [hedge_iff])
  refine ⟨hE, hAf, hAt, fun f ⟨hfE, hfA⟩ => ?_⟩
  let _ := btStrMod_tower K T s hs
  have hsmul : ∀ (a : BrauerTreeAlgebra K T) (v : btStrSpace K s), f (a • v) = a • f v := by
    let sub : Subalgebra K (BrauerTreeAlgebra K T) :=
      { carrier := {a | ∀ v, f (a • v) = a • f v}
        mul_mem' := fun ha hb v => by rw [mul_smul, ha, hb, mul_smul]
        one_mem' := fun v => by rw [one_smul, one_smul]
        add_mem' := fun ha hb v => by rw [add_smul, map_add, ha, hb, add_smul]
        zero_mem' := fun v => by rw [zero_smul, map_zero, zero_smul]
        algebraMap_mem' := fun c v => by rw [algebraMap_smul, algebraMap_smul, map_smul] }
    intro a; rcases RingQuot.mkAlgHom_surjective K (BrauerTreeRel K T) a with ⟨z, rfl⟩
    exact FreeAlgebra.induction K (T.Edge ⊕ T.tree.Dart)
      (motive := fun w => RingQuot.mkAlgHom K (BrauerTreeRel K T) w ∈ sub)
      (fun c => by rw [AlgHom.commutes]; exact sub.algebraMap_mem c)
      (fun g => by
        rcases g with ε | d
        · intro v
          have h0 := hfE ((btEdgeEquiv T).symm ε) v
          simp only [btE, btMk, (btEdgeEquiv T).apply_symm_apply] at h0
          exact h0
        · exact hfA d)
      (fun _ _ ha hb => by rw [map_mul]; exact sub.mul_mem ha hb)
      (fun _ _ ha hb => by rw [map_add]; exact sub.add_mem ha hb) z
  exact ⟨{ toFun := f, map_add' := map_add f, map_smul' := hsmul }, fun _ => rfl⟩

/-- Matrix-entry laws for every `B`-linear map `φ : M(s₁) →ₗ[B] M(s₂)`, yielding the Krause
string-order inequality, `IsSplitLocalAlg K (End_B(M(s)))`, and pairwise non-isomorphism. -/
private lemma btStrHom_laws (K : Type u) [Field K] (T : BrauerTree) {s₁ s₂ : BTStr T}
    (h₁ : btValid T s₁) (h₂ : btValid T s₂) :
    let _ := T.instDecidableEq
    let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
    ∀ (φ : btStrSpace K s₁ →ₗ[BrauerTreeAlgebra K T] btStrSpace K s₂),
      let M : Fin (s₁.2.length + 1) → Fin (s₂.2.length + 1) → K :=
        fun p q => φ (Pi.single p 1) q
      (∀ p q, M p q ≠ 0 → btDarts T s₁.1 s₁.2 p.1 = btDarts T s₂.1 s₂.2 q.1) ∧
      (∀ p (hp : p.1 < s₁.2.length) q, s₁.2[p.1]'hp = false →
        M ⟨p.1 + 1, by omega⟩ q =
          if hq : 0 < q.1 ∧ (∃ hq' : 0 < q.1, s₂.2[q.1 - 1]'(by omega) = false ∧
            btDarts T s₁.1 s₁.2 (p.1 + 1) = btDarts T s₂.1 s₂.2 q.1)
          then M p ⟨q.1 - 1, by omega⟩ else 0) ∧
      (∀ p (hp : 0 < p.1) q, s₁.2[p.1 - 1]'(by omega) = true →
        M ⟨p.1 - 1, by omega⟩ q =
          if hq : q.1 < s₂.2.length ∧ (∃ hq' : q.1 < s₂.2.length, s₂.2[q.1]'hq' = true ∧
            btDarts T s₁.1 s₁.2 (p.1 - 1) = btDarts T s₂.1 s₂.2 q.1)
          then M p ⟨q.1 + 1, by omega⟩ else 0) ∧
      (∀ p q (hq : q.1 < s₂.2.length), s₂.2[q.1]'hq = false →
        M p q = if hp : p.1 < s₁.2.length ∧ (∃ hp' : p.1 < s₁.2.length, s₁.2[p.1]'hp' = false ∧
          btDarts T s₂.1 s₂.2 (q.1 + 1) = btDarts T s₁.1 s₁.2 (p.1 + 1))
          then M ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ else 0) ∧
      (∀ p q (hq : 0 < q.1), s₂.2[q.1 - 1]'(by omega) = true →
        M p q = if hp : 0 < p.1 ∧ (∃ hp' : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true ∧
          btDarts T s₂.1 s₂.2 (q.1 - 1) = btDarts T s₁.1 s₁.2 (p.1 - 1))
          then M ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩ else 0) ∧
      (∀ p q, M p q ≠ 0 →
        btLeftLe (btLArm s₁.2 p.1) (btLArm s₂.2 q.1) ∧
        btRightLe (btRArm s₁.2 p.1) (btRArm s₂.2 q.1)) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
  rcases btStrAct_gen K T s₁ h₁ with ⟨hE1, hAf1, hAt1, _⟩
  rcases btStrAct_gen K T s₂ h₂ with ⟨hE2, hAf2, hAt2, _⟩
  rcases btD0s_spec T with ⟨_, _, hd0_cov, _, _⟩
  rcases btDarts_basic T with ⟨hd_col, hd_step, _, _, _⟩
  have hcf1 : ∀ k, btColor T (btDarts T s₁.1 s₁.2 k).fst = false :=
    fun k => (hd_col _ _ _).trans h₁.1
  have hcf2 : ∀ k, btColor T (btDarts T s₂.1 s₂.2 k).fst = false :=
    fun k => (hd_col _ _ _).trans h₂.1
  have hct : ∀ d : T.tree.Dart, btColor T d.fst = false → btColor T d.symm.fst = true :=
    fun d hc => by
      have h1 : btColor T d.symm.fst = !btColor T d.fst := btColor_adj T d.adj
      rw [h1, hc]; rfl
  intro _ _ _ φ M
  have hdart : ∀ p q, M p q ≠ 0 → btDarts T s₁.1 s₁.2 p.1 = btDarts T s₂.1 s₂.2 q.1 :=
    fun p q hnz => by
      rcases hd0_cov (btDarts T s₁.1 s₁.2 p.1) (hcf1 p.1) with ⟨j, hj⟩
      have he : btE K T j • (Pi.single p 1 : btStrSpace K s₁) = Pi.single p 1 := by
        ext r; rw [hE1]; by_cases hr : r = p
        · subst hr; simp [hj]
        · simp [Pi.single_eq_of_ne hr]
      have := congrFun (φ.map_smul (btE K T j) (Pi.single p 1)) q
      rw [he, hE2] at this; split_ifs at this with h2
      · exact hj.symm.trans h2.symm
      · exact absurd this hnz
  have hstep1 : ∀ p (hp : p.1 < s₁.2.length) q, s₁.2[p.1]'hp = false →
      M ⟨p.1 + 1, by omega⟩ q =
        if hq : 0 < q.1 ∧ (∃ hq' : 0 < q.1, s₂.2[q.1 - 1]'(by omega) = false ∧
          btDarts T s₁.1 s₁.2 (p.1 + 1) = btDarts T s₂.1 s₂.2 q.1)
        then M p ⟨q.1 - 1, by omega⟩ else 0 := fun p hp q hf => by
    let d := btDarts T s₁.1 s₁.2 (p.1 + 1)
    have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) =
        Pi.single ⟨p.1 + 1, by omega⟩ 1 := by
      ext r; rw [hAf1 d _ r (hcf1 _)]
      by_cases hr : r.1 = p.1 + 1
      · have hre : r = ⟨p.1 + 1, by omega⟩ := Fin.ext hr
        rw [hre]; simp [hf, d]
      · rw [Pi.single_eq_of_ne (fun h => hr (congrArg Fin.val h))]
        symm; split_ifs with u1 u2
        · rw [Pi.single_apply, if_neg fun h => hr (by
            have := congrArg Fin.val h; dsimp at this; omega)]
        · rfl
        · rfl
    have hsm := congrFun (φ.map_smul (btA K T d) (Pi.single p 1)) q
    rw [ha] at hsm; dsimp only [M]; rw [hsm, hAf2 d _ q (hcf1 _)]
    by_cases hq : 0 < q.1
    · rw [dif_pos hq]; split_ifs with u1 u2
      · rfl
      · exact False.elim (u2 ⟨hq, hq, u1⟩)
      · next u2' => exact False.elim (u1 u2'.2.choose_spec)
      · rfl
    · rw [dif_neg hq, dif_neg fun h => hq h.1]
  have hstep2 : ∀ p (hp : 0 < p.1) q, s₁.2[p.1 - 1]'(by omega) = true →
      M ⟨p.1 - 1, by omega⟩ q =
        if hq : q.1 < s₂.2.length ∧ (∃ hq' : q.1 < s₂.2.length, s₂.2[q.1]'hq' = true ∧
          btDarts T s₁.1 s₁.2 (p.1 - 1) = btDarts T s₂.1 s₂.2 q.1)
        then M p ⟨q.1 + 1, by omega⟩ else 0 := fun p hp q ht => by
    let d := (btDarts T s₁.1 s₁.2 (p.1 - 1)).symm
    have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) =
        Pi.single ⟨p.1 - 1, by omega⟩ 1 := by
      ext r; rw [hAt1 d _ r (hct _ (hcf1 _))]
      by_cases hr : r.1 = p.1 - 1
      · have hre : r = ⟨p.1 - 1, by omega⟩ := Fin.ext hr
        rw [hre]; rw [dif_pos (by dsimp; have := p.2; omega), if_pos ⟨ht, rfl⟩]
        simp [show p.1 - 1 + 1 = p.1 by omega]
      · rw [Pi.single_eq_of_ne fun h => hr (congrArg Fin.val h)]
        symm; split_ifs with u1 u2
        · rw [Pi.single_apply, if_neg fun h => hr (by
            have := congrArg Fin.val h; dsimp at this; omega)]
        · rfl
        · rfl
    have hsm := congrFun (φ.map_smul (btA K T d) (Pi.single p 1)) q
    rw [ha] at hsm; dsimp only [M]; rw [hsm, hAt2 d _ q (hct _ (hcf1 _))]
    have hsi : ∀ x y : T.tree.Dart, x.symm = y.symm ↔ x = y :=
      fun _ _ => SimpleGraph.Dart.symm_involutive.injective.eq_iff
    simp only [d, hsi]
    by_cases hq : q.1 < s₂.2.length
    · rw [dif_pos hq]; split_ifs with u1 u2
      · rfl
      · exact False.elim (u2 ⟨hq, hq, u1⟩)
      · next u2' => exact False.elim (u1 u2'.2.choose_spec)
      · rfl
    · rw [dif_neg hq, dif_neg fun h => hq h.1]
  have hstep3 : ∀ p q (hq : q.1 < s₂.2.length), s₂.2[q.1]'hq = false →
      M p q = if hp : p.1 < s₁.2.length ∧ (∃ hp' : p.1 < s₁.2.length, s₁.2[p.1]'hp' = false ∧
        btDarts T s₂.1 s₂.2 (q.1 + 1) = btDarts T s₁.1 s₁.2 (p.1 + 1))
        then M ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ else 0 := fun p q hq hf => by
    let d := btDarts T s₂.1 s₂.2 (q.1 + 1)
    have h2 : (btA K T d • φ (Pi.single p 1)) ⟨q.1 + 1, by omega⟩ = M p q := by
      rw [hAf2 d _ _ (hcf2 _), dif_pos (Nat.succ_pos q.1)]; simp [hf, d, M]
    rw [← h2, ← φ.map_smul]
    by_cases hp : ∃ hp1 : p.1 < s₁.2.length, s₁.2[p.1]'hp1 = false ∧
        d = btDarts T s₁.1 s₁.2 (p.1 + 1)
    · rcases hp with ⟨hp1, hp2, hp3⟩
      have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) =
          Pi.single ⟨p.1 + 1, by omega⟩ 1 := by
        ext r; rw [hAf1 d _ r (hcf2 _)]
        by_cases hr : r.1 = p.1 + 1
        · rw [show r = ⟨p.1 + 1, by omega⟩ from Fin.ext hr]; simp [hp2, hp3]
        · rw [Pi.single_eq_of_ne fun h => hr (congrArg Fin.val h)]
          split_ifs; exacts [by simp [show (⟨r.1 - 1, by omega⟩ : Fin _) ≠ p from
            fun h => hr (by have := congrArg Fin.val h; simp at this; omega)], rfl, rfl]
      rw [ha, dif_pos ⟨hp1, hp1, hp2, hp3⟩]
    · have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) = 0 := by
        ext r; rw [hAf1 d _ r (hcf2 _)]; dsimp only [Pi.zero_apply]
        split_ifs with u1 u2
        · by_cases hr : r.1 - 1 = p.1
          · exfalso; apply hp; refine ⟨by omega, ?_, ?_⟩
            · simpa [hr] using u2.1
            · simpa [show p.1 + 1 = r.1 by omega] using u2.2
          · simp [show (⟨r.1 - 1, by omega⟩ : Fin _) ≠ p from fun h => hr (by
            have := congrArg Fin.val h; simp at this; omega)]
        · rfl
        · rfl
      rw [ha, map_zero, Pi.zero_apply, dif_neg fun ⟨u1, _, u2, u3⟩ => hp ⟨u1, u2, u3⟩]
  have hstep4 : ∀ p q (hq : 0 < q.1), s₂.2[q.1 - 1]'(by omega) = true →
      M p q = if hp : 0 < p.1 ∧ (∃ hp' : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true ∧
        btDarts T s₂.1 s₂.2 (q.1 - 1) = btDarts T s₁.1 s₁.2 (p.1 - 1))
        then M ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩ else 0 := fun p q hq ht => by
    let d := (btDarts T s₂.1 s₂.2 (q.1 - 1)).symm
    have h2 : (btA K T d • φ (Pi.single p 1)) ⟨q.1 - 1, by omega⟩ = M p q := by
      rw [hAt2 d _ _ (hct _ (hcf2 _)), dif_pos (by dsimp; have := q.2; omega), if_pos ⟨ht, rfl⟩]
      simp [show q.1 - 1 + 1 = q.1 by omega, M]
    rw [← h2, ← φ.map_smul]
    by_cases hp : 0 < p.1 ∧ (∃ hp' : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true ∧
        btDarts T s₂.1 s₂.2 (q.1 - 1) = btDarts T s₁.1 s₁.2 (p.1 - 1))
    · rcases hp with ⟨hp1, _, hp2, hp3⟩
      have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) =
          Pi.single ⟨p.1 - 1, by omega⟩ 1 := by
        ext r; rw [hAt1 d _ r (hct _ (hcf2 _))]
        by_cases hr : r.1 = p.1 - 1
        · have hre : r = ⟨p.1 - 1, by omega⟩ := Fin.ext hr; rw [hre]
          rw [dif_pos (by dsimp; have := p.2; omega), if_pos ⟨hp2, congrArg SimpleGraph.Dart.symm
            hp3⟩]
          simp [show p.1 - 1 + 1 = p.1 by omega]
        · rw [Pi.single_eq_of_ne fun h => hr (congrArg Fin.val h)]
          split_ifs; exacts [by simp [show (⟨r.1 + 1, by omega⟩ : Fin _) ≠ p from
            fun h => hr (by have := congrArg Fin.val h; simp at this; omega)], rfl, rfl]
      rw [ha, dif_pos ⟨hp1, hp1, hp2, hp3⟩]
    · have ha : btA K T d • (Pi.single p 1 : btStrSpace K s₁) = 0 := by
        ext r; rw [hAt1 d _ r (hct _ (hcf2 _))]; dsimp only [Pi.zero_apply]
        split_ifs with u1 u2
        · by_cases hr : r.1 + 1 = p.1
          · exfalso; apply hp; refine ⟨by omega, by omega, by simpa [← hr] using u2.1,
              SimpleGraph.Dart.symm_involutive.injective (by simpa [← hr] using u2.2)⟩
          · simp [show (⟨r.1 + 1, by omega⟩ : Fin _) ≠ p from fun h => hr (by
            have := congrArg Fin.val h; simp at this; omega)]
        · rfl
        · rfl
      rw [ha, map_zero, Pi.zero_apply, dif_neg hp]
  -- Left & right Krause-order monotonicity by 5-line induction.
  have htl : ∀ (bs : List Bool) (k : ℕ) (hk : 0 < k) (hk2 : k ≤ bs.length),
      btLArm bs k = (bs[k - 1]'(by omega)) :: btLArm bs (k - 1) := fun bs k hk hk2 => by
    dsimp [btLArm]; conv_lhs => rw [show k = (k - 1) + 1 by omega, List.take_add_one]
    simp [List.getElem?_eq_getElem (by omega : k - 1 < bs.length)]
  have htr : ∀ (bs : List Bool) (k : ℕ) (hk : k < bs.length),
      (btRArm bs k).map Bool.not =
        (!(bs[k]'hk)) :: (btRArm bs (k + 1)).map Bool.not := fun bs k hk => by
    dsimp [btRArm]; rw [← List.cons_getElem_drop_succ (h := hk)]; rfl
  have hL_ord : ∀ (N : ℕ) p q, p.1 + q.1 = N → M p q ≠ 0 →
      btLeftLe (btLArm s₁.2 p.1) (btLArm s₂.2 q.1) := by
    intro N; induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro p q hN hnz
      by_cases hp0 : p.1 = 0
      · have hL1 : btLArm s₁.2 p.1 = [] := by simp [btLArm, hp0]
        rw [hL1]; by_cases hq0 : q.1 = 0
        · simp [btLArm, hq0, btLeftLe]
        · rw [htl s₂.2 q.1 (by omega) (by have := q.2; omega)]
          cases hqb : s₂.2[q.1 - 1]'(by omega)
          · trivial
          · rw [hstep4 p q (by omega) hqb, dif_neg (by omega)] at hnz; exact absurd rfl hnz
      · rw [htl s₁.2 p.1 (by omega) (by have := p.2; omega)]
        cases hpb : s₁.2[p.1 - 1]'(by omega)
        · have heq := hstep1 ⟨p.1 - 1, by omega⟩ (by dsimp; have := p.2; omega) q
            (by simpa using hpb)
          simp only [show (⟨p.1 - 1 + 1, _⟩ : Fin _) = p from Fin.ext (by dsimp; omega)] at heq
          rw [heq] at hnz
          have hq := Classical.byContradiction fun hn => hnz (dif_neg hn)
          rw [dif_pos hq] at hnz; rcases hq with ⟨hq1, _, hqb, _⟩
          rw [htl s₂.2 q.1 hq1 (by have := q.2; omega), hqb]
          exact ih (p.1 - 1 + (q.1 - 1)) (by omega) ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩ rfl hnz
        · by_cases hq0 : q.1 = 0
          · simp [btLArm, hq0, btLeftLe]
          · rw [htl s₂.2 q.1 (by omega) (by have := q.2; omega)]
            cases hqb : s₂.2[q.1 - 1]'(by omega)
            · trivial
            · rw [hstep4 p q (by omega) hqb] at hnz
              have hp' := Classical.byContradiction fun hn => hnz (dif_neg hn)
              rw [dif_pos hp'] at hnz
              exact ih (p.1 - 1 + (q.1 - 1)) (by omega) _ _ rfl hnz
  have hR_ord : ∀ (N : ℕ) p q, (s₁.2.length - p.1) + (s₂.2.length - q.1) = N → M p q ≠ 0 →
      btRightLe (btRArm s₁.2 p.1) (btRArm s₂.2 q.1) := by
    intro N; induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro p q hN hnz; dsimp only [btRightLe]
      by_cases hp : p.1 < s₁.2.length
      · rw [htr s₁.2 p.1 hp]
        cases hpb : s₁.2[p.1]'hp
        · by_cases hq : q.1 < s₂.2.length
          · rw [htr s₂.2 q.1 hq]
            cases hqb : s₂.2[q.1]'hq
            · rw [hstep3 p q hq hqb] at hnz
              have hp' := Classical.byContradiction fun hn => hnz (dif_neg hn)
              rw [dif_pos hp'] at hnz
              exact ih _ (by dsimp; omega) ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ rfl hnz
            · trivial
          · have : (btRArm s₂.2 q.1).map Bool.not = [] := by
              simp [btRArm, List.drop_eq_nil_of_le (by omega : s₂.2.length ≤ q.1)]
            rw [this]; trivial
        · have heq := hstep2 ⟨p.1 + 1, by omega⟩ (Nat.succ_pos p.1) q (by simpa using hpb)
          simp only [Nat.add_sub_cancel, show (⟨p.1, p.2⟩ : Fin _) = p from rfl] at heq
          rw [heq] at hnz
          have hq := Classical.byContradiction fun hn => hnz (dif_neg hn)
          rw [dif_pos hq] at hnz; rcases hq with ⟨hq1, _, hqb, _⟩
          rw [htr s₂.2 q.1 hq1, hqb]
          exact ih _ (by dsimp; omega) ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ rfl hnz
      · have hR1 : (btRArm s₁.2 p.1).map Bool.not = [] := by
          simp [btRArm, List.drop_eq_nil_of_le (by omega : s₁.2.length ≤ p.1)]
        rw [hR1]; by_cases hq : q.1 < s₂.2.length
        · rw [htr s₂.2 q.1 hq]
          cases hqb : s₂.2[q.1]'hq
          · rw [hstep3 p q hq hqb, dif_neg (by omega)] at hnz; exact absurd rfl hnz
          · trivial
        · simp [btRArm, List.drop_eq_nil_of_le (by omega : s₂.2.length ≤ q.1), btLeftLe]
  exact ⟨hdart, hstep1, hstep2, hstep3, hstep4,
    fun p q hnz => ⟨hL_ord _ p q rfl hnz, hR_ord _ p q rfl hnz⟩⟩

/-! ### 7D.2. Split locality, non-isomorphism, AR mesh maps, and radical factorization -/
lemma btStr_splitLocal_noniso (K : Type u) [Field K] (T : BrauerTree) :
    (∀ (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
      IsSplitLocalAlg K (Module.End (BrauerTreeAlgebra K T) (btStrSpace K s))) ∧
    (∀ (s₁ s₂ : BTStr T) (h₁ : btValid T s₁) (h₂ : btValid T s₂),
      let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
      Nonempty (btStrSpace K s₁ ≃ₗ[BrauerTreeAlgebra K T] btStrSpace K s₂) → s₁ = s₂) ∧
    (∀ (j : Fin T.numEdges) (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs
      ¬ Nonempty (btProj K T j ≃ₗ[BrauerTreeAlgebra K T] btStrSpace K s)) ∧
    (∀ (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs
      ∃ (j : Fin T.numEdges) (f : btStrSpace K s →ₗ[BrauerTreeAlgebra K T] btProj K T j),
        f ≠ 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  rcases btLeftLe_order with ⟨hL_refl, hL_anti, hL_trans, hL_tot⟩
  have hR_anti : ∀ {a b}, btRightLe a b → btRightLe b a → a = b := fun h1 h2 =>
    List.map_injective_iff.mpr (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
      (hL_anti h1 h2)
  have hR_trans : ∀ {a b c}, btRightLe a b → btRightLe b c → btRightLe a c :=
    fun h1 h2 => hL_trans h1 h2
  have hR_tot : ∀ a b, btRightLe a b ∨ btRightLe b a := fun a b => hL_tot _ _
  -- Lexicographic Krause order `(btLArm bs p, btRArm bs p)` is a strict linear order on `Fin(n+1)`:
  let kLe (bs : List Bool) (p q : ℕ) : Prop :=
    btLeftLe (btLArm bs p) (btLArm bs q) ∧
      (btLArm bs p = btLArm bs q → btRightLe (btRArm bs p) (btRArm bs q))
  have hkLe_eq : ∀ (bs : List Bool) {p q : ℕ}, p ≤ bs.length → q ≤ bs.length →
      btLArm bs p = btLArm bs q → p = q := fun bs {p q} hp hq he => by
    have := congrArg List.length he
    simp only [btLArm, List.length_reverse, List.length_take, min_eq_left hp, min_eq_left hq]
      at this
    exact this
  have hkLe_tot : ∀ bs p q, kLe bs p q ∨ kLe bs q p := fun bs p q => by
    by_cases he : btLArm bs p = btLArm bs q
    · exact (hR_tot (btRArm bs p) (btRArm bs q)).imp
        (fun h => ⟨he ▸ hL_refl _, fun _ => h⟩) (fun h => ⟨he ▸ hL_refl _, fun _ => h⟩)
    · exact (hL_tot (btLArm bs p) (btLArm bs q)).imp
        (fun h => ⟨h, fun h' => absurd h' he⟩) (fun h => ⟨h, fun h' => absurd h'.symm he⟩)
  have hkLe_trans : ∀ bs {a b c}, kLe bs a b → kLe bs b c → kLe bs a c :=
    fun bs {_ _ _} ⟨h1, g1⟩ ⟨h2, g2⟩ => ⟨hL_trans h1 h2, fun hac => by
      have hab := hL_anti h1 (hac ▸ h2); exact hR_trans (g1 hab) (g2 (hab.symm.trans hac))⟩
  have hex_minmax : ∀ (bs : List Bool),
      (∃ p : Fin (bs.length + 1), ∀ q : Fin (bs.length + 1), kLe bs p.1 q.1) ∧
      (∃ p : Fin (bs.length + 1), ∀ q : Fin (bs.length + 1), kLe bs q.1 p.1) := fun bs => by
    have aux : ∀ m : ℕ, m ≤ bs.length →
        (∃ p : Fin (bs.length + 1), p.1 ≤ m ∧ ∀ q ≤ m, kLe bs p.1 q) ∧
        (∃ p : Fin (bs.length + 1), p.1 ≤ m ∧ ∀ q ≤ m, kLe bs q p.1) := by
      intro m; induction m with
      | zero =>
        intro _
        have h0 : kLe bs 0 0 := ⟨hL_refl _, fun _ => hL_refl _⟩
        exact ⟨⟨⟨0, Nat.succ_pos _⟩, le_rfl, fun q hq => (Nat.eq_zero_of_le_zero hq).symm ▸ h0⟩,
               ⟨⟨0, Nat.succ_pos _⟩, le_rfl, fun q hq => (Nat.eq_zero_of_le_zero hq).symm ▸ h0⟩⟩
      | succ m ih =>
        intro hm; rcases ih (by omega) with ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩
        let pm : Fin (bs.length + 1) := ⟨m + 1, by omega⟩
        refine ⟨?_, ?_⟩
        · rcases hkLe_tot bs p₁.1 pm.1 with h | h
          · exact ⟨p₁, by omega, fun q hq => by
              rcases eq_or_lt_of_le hq with rfl | hlt
              · exact h
              · exact h1 q (by omega)⟩
          · exact ⟨pm, le_rfl, fun q hq => by
              rcases eq_or_lt_of_le hq with rfl | hlt
              · exact ⟨hL_refl _, fun _ => hL_refl _⟩
              · exact hkLe_trans bs h (h1 q (by omega))⟩
        · rcases hkLe_tot bs pm.1 p₂.1 with h | h
          · exact ⟨p₂, by omega, fun q hq => by
              rcases eq_or_lt_of_le hq with rfl | hlt
              · exact h
              · exact h2 q (by omega)⟩
          · exact ⟨pm, le_rfl, fun q hq => by
              rcases eq_or_lt_of_le hq with rfl | hlt
              · exact ⟨hL_refl _, fun _ => hL_refl _⟩
              · exact hkLe_trans bs (h2 q (by omega)) h⟩
    rcases aux bs.length le_rfl with ⟨⟨p₁, _, h1⟩, ⟨p₂, _, h2⟩⟩
    exact ⟨⟨p₁, fun q => h1 q.1 (by omega)⟩, ⟨p₂, fun q => h2 q.1 (by omega)⟩⟩
  -- Linear expansion `φ v q = ∑ p, v p * φ (Pi.single p 1) q`:
  have hmat_exp : ∀ {s₁ s₂ : BTStr T} (h₁ : btValid T s₁) (h₂ : btValid T s₂),
      let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
      ∀ (φ : btStrSpace K s₁ →ₗ[Alg] btStrSpace K s₂) (v : btStrSpace K s₁) q,
        φ v q = ∑ p : Fin (s₁.2.length + 1), v p * φ (Pi.single p 1) q :=
    fun h₁ h₂ φ v q => by
      let _ := btStrModInst K T _ h₁; let _ := btStrModInst K T _ h₂
      let _ := btStrMod_tower K T _ h₁; let _ := btStrMod_tower K T _ h₂
      have hv : v = ∑ p, v p • Pi.single p (1 : K) := by ext p; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply]
  -- 1. `IsSplitLocalAlg K (End_B(M(s)))`:
  have hsp : ∀ (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
      IsSplitLocalAlg K (Module.End Alg (btStrSpace K s)) := fun s hs => by
    let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
    have hdiag : ∀ (φ : Module.End Alg (btStrSpace K s)) (p : Fin (s.2.length + 1)),
        φ (Pi.single p 1) p = φ (Pi.single 0 1) 0 := fun φ p => by
      rcases btStrHom_laws K T hs hs φ with ⟨_, hf1, ht1, _, _, _⟩
      have step : ∀ k (hk : k < s.2.length),
          φ (Pi.single ⟨k + 1, by omega⟩ 1) ⟨k + 1, by omega⟩ =
            φ (Pi.single ⟨k, by omega⟩ 1) ⟨k, by omega⟩ := fun k hk => by
        cases hb : s.2[k]'hk
        · simpa [hb] using hf1 ⟨k, by omega⟩ hk ⟨k + 1, by omega⟩ hb
        · have h0 := ht1 ⟨k + 1, by omega⟩ (Nat.succ_pos k) ⟨k, by omega⟩
            (by simpa only [Nat.add_sub_cancel] using hb)
          rw [dif_pos ⟨hk, hk, hb, rfl⟩] at h0; exact h0.symm
      have ind : ∀ k (hk : k ≤ s.2.length),
          φ (Pi.single ⟨k, by omega⟩ 1) ⟨k, by omega⟩ = φ (Pi.single 0 1) 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih => intro hk; exact (step k (by omega)).trans (ih (by omega))
      exact ind p.1 (by omega)
    have hnt : Nontrivial (Module.End Alg (btStrSpace K s)) :=
      ⟨⟨1, 0, fun h => one_ne_zero (α := K) (by
        simpa using congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0)⟩⟩
    let N : Set (Module.End Alg (btStrSpace K s)) := {φ | φ (Pi.single 0 1) 0 = 0}
    have hstrict : ∀ {φ : Module.End Alg (btStrSpace K s)}, φ ∈ N →
        ∀ p q, φ (Pi.single p 1) q ≠ 0 → kLe s.2 p.1 q.1 ∧ p ≠ q := fun {φ} hφ p q hnz => by
      have hpq : p ≠ q := fun he => hnz (he ▸ (hdiag φ p).trans hφ)
      have ho := (btStrHom_laws K T hs hs φ).2.2.2.2.2 p q hnz
      exact ⟨⟨ho.1, fun _ => ho.2⟩, hpq⟩
    have hmul_mem : ∀ φ ψ : Module.End Alg (btStrSpace K s),
        φ (Pi.single 0 1) 0 = 0 ∨ ψ (Pi.single 0 1) 0 = 0 →
        (φ * ψ) (Pi.single 0 1) 0 = 0 := fun φ ψ hor => by
      change φ (ψ (Pi.single 0 1)) 0 = 0
      rw [hmat_exp hs hs φ (ψ (Pi.single 0 1)) 0]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : ψ (Pi.single 0 1) r = 0
      · simp [h1]
      · by_cases h2 : φ (Pi.single r 1) 0 = 0
        · simp [h2]
        · have o1 := (btStrHom_laws K T hs hs ψ).2.2.2.2.2 0 r h1
          have o2 := (btStrHom_laws K T hs hs φ).2.2.2.2.2 r 0 h2
          have hr0 : r = 0 := Fin.ext (hkLe_eq s.2 (by omega) (by omega) (hL_anti o2.1 o1.1))
          subst hr0; rcases hor with h | h <;> simp [h]
    have hnil : ∀ φ ∈ N, IsNilpotent φ := fun φ hφ => by
      -- Strict-chain length along `kLe`: `(φ ^ m) (Pi.single p 1) q ≠ 0` implies a strictly
      -- increasing `kLe`-chain of length `m`, so `φ ^ (s.2.length + 1) = 0`.
      have hch : ∀ m p q, (φ ^ m) (Pi.single p 1) q ≠ 0 →
          ∃ f : Fin (m + 1) → Fin (s.2.length + 1),
            ∀ a b : Fin (m + 1), a.1 < b.1 → f a ≠ f b := by
        intro m; induction m with
        | zero => intro _ _ _; exact ⟨fun _ => 0, fun a b h => by omega⟩
        | succ m ih =>
          intro p q hnz
          rw [pow_succ', Module.End.mul_apply, hmat_exp hs hs φ _ q] at hnz
          rcases Finset.exists_ne_zero_of_sum_ne_zero hnz with ⟨r, _, hr⟩
          have hr1 : (φ ^ m) (Pi.single p 1) r ≠ 0 := left_ne_zero_of_mul hr
          have hr2 : φ (Pi.single r 1) q ≠ 0 := right_ne_zero_of_mul hr
          have hchain : ∀ k a b, (φ ^ k) (Pi.single a 1) b ≠ 0 →
              kLe s.2 a.1 b.1 ∧ (0 < k → a ≠ b) := by
            intro k; induction k with
            | zero =>
              intro a b h0; simp only [pow_zero, Module.End.one_apply] at h0
              have : a = b := by by_contra h; simp [h] at h0
              subst this; exact ⟨⟨hL_refl _, fun _ => hL_refl _⟩, fun h => by omega⟩
            | succ k ihk =>
              intro a b h0
              rw [pow_succ', Module.End.mul_apply, hmat_exp hs hs φ _ b] at h0
              rcases Finset.exists_ne_zero_of_sum_ne_zero h0 with ⟨w, _, hw⟩
              rcases ihk a w (left_ne_zero_of_mul hw) with ⟨hkw, _⟩
              rcases hstrict hφ w b (right_ne_zero_of_mul hw) with ⟨hwb, hne⟩
              refine ⟨hkLe_trans s.2 hkw hwb, fun _ he => hne ?_⟩
              subst he
              exact Fin.ext (hkLe_eq s.2 (by omega) (by omega) (hL_anti hwb.1 hkw.1))
          clear ih
          have : ∀ k a b, (φ ^ k) (Pi.single a 1) b ≠ 0 →
              ∃ f : Fin (k + 1) → Fin (s.2.length + 1), f 0 = a ∧ f (Fin.last k) = b ∧
                ∀ u v : Fin (k + 1), u.1 < v.1 → kLe s.2 (f u).1 (f v).1 ∧ f u ≠ f v := by
            intro k; induction k with
            | zero =>
              intro a b h0; simp only [pow_zero, Module.End.one_apply] at h0
              have : b = a := by by_contra h; simp [h] at h0
              exact ⟨fun _ => a, rfl, this.symm, fun u v h => by omega⟩
            | succ k ihk =>
              intro a b h0
              rw [pow_succ', Module.End.mul_apply, hmat_exp hs hs φ _ b] at h0
              rcases Finset.exists_ne_zero_of_sum_ne_zero h0 with ⟨w, _, hw⟩
              rcases ihk a w (left_ne_zero_of_mul hw) with ⟨f, hf0, hfl, hfo⟩
              rcases hstrict hφ w b (right_ne_zero_of_mul hw) with ⟨hwb, hne⟩
              let g : Fin (k + 2) → Fin (s.2.length + 1) := Fin.lastCases b f
              have hg0 : g 0 = a := by
                change Fin.lastCases b f (0 : Fin (k + 1)).castSucc = a
                rw [Fin.lastCases_castSucc]; exact hf0
              refine ⟨g, hg0, Fin.lastCases_last, fun u v huv => ?_⟩
              refine Fin.lastCases (fun h => absurd h (by have := v.2; simp; omega))
                (fun u' => Fin.lastCases (fun _ => ?_) (fun v' h => ?_) v) u huv
              · dsimp only [g]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ u'.2) with hue | hult
                · have : u' = Fin.last k := Fin.ext hue
                  rw [this, hfl]; exact ⟨hwb, hne⟩
                · rcases hfo u' (Fin.last k) hult with ⟨h1, _⟩
                  rw [hfl] at h1
                  exact ⟨hkLe_trans s.2 h1 hwb, fun he => hne
                    (Fin.ext (hkLe_eq s.2 (by omega) (by omega) (hL_anti hwb.1 (he ▸ h1.1))))⟩
              · dsimp only [g]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
                exact hfo u' v' h
          rcases this (m + 1) p q (by
            rw [pow_succ', Module.End.mul_apply, hmat_exp hs hs φ _ q]; exact hnz) with
            ⟨f, _, _, hfo⟩
          exact ⟨f, fun u v h => (hfo u v h).2⟩
      refine ⟨s.2.length + 1, LinearMap.ext fun v => funext fun q => ?_⟩
      rw [LinearMap.zero_apply, Pi.zero_apply, hmat_exp hs hs _ v q]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h0 : (φ ^ (s.2.length + 1)) (Pi.single p 1) q = 0
      · simp [h0]
      · rcases hch (s.2.length + 1) p q h0 with ⟨f, hf⟩
        have hinj : Function.Injective f := fun a b he => by
          rcases lt_trichotomy a.1 b.1 with h | h | h
          · exact absurd he (hf a b h)
          · exact Fin.ext h
          · exact absurd he.symm (hf b a h)
        have := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin] at this; omega
    let Nsub : Submodule K (Module.End Alg (btStrSpace K s)) :=
      { carrier := { φ | φ (Pi.single 0 1) 0 = 0 }
        add_mem' := fun {a b} ha hb => by
          have ha' : a (Pi.single 0 1) 0 = 0 := ha
          have hb' : b (Pi.single 0 1) 0 = 0 := hb
          change a (Pi.single 0 1) 0 + b (Pi.single 0 1) 0 = 0; rw [ha', hb', add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha => by
          have ha' : a (Pi.single 0 1) 0 = 0 := ha
          change c * a (Pi.single 0 1) 0 = 0; rw [ha', mul_zero] }
    refine ⟨hnt, Nsub,
      fun φ hφ ψ => ⟨hmul_mem φ ψ (Or.inl hφ), hmul_mem ψ φ (Or.inr hφ)⟩,
      fun φ hφ => hnil φ hφ, fun φ => ⟨φ (Pi.single 0 1) 0, ?_⟩⟩
    change (φ - algebraMap K (Module.End Alg (btStrSpace K s)) (φ (Pi.single 0 1) 0))
      (Pi.single 0 1) 0 = 0
    simp [Algebra.algebraMap_eq_smul_one]
  -- 2. Non-isomorphism `M(s₁) ≃ₗ[B] M(s₂) → s₁ = s₂`:
  have hni : ∀ (s₁ s₂ : BTStr T) (h₁ : btValid T s₁) (h₂ : btValid T s₂),
      let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
      Nonempty (btStrSpace K s₁ ≃ₗ[Alg] btStrSpace K s₂) → s₁ = s₂ :=
    fun s₁ s₂ h₁ h₂ ⟨eqv⟩ => by
      let _ := btStrModInst K T s₁ h₁; let _ := btStrModInst K T s₂ h₂
      rcases (hex_minmax s₁.2).1 with ⟨p, _⟩
      have h1 : eqv.symm (eqv (Pi.single p 1)) p = 1 := by simp
      have h1' : eqv.symm.toLinearMap (eqv (Pi.single p 1)) p = 1 := h1
      rw [hmat_exp h₂ h₁ eqv.symm.toLinearMap _ p] at h1'; replace h1 := h1'
      have hnz : ∃ q, eqv (Pi.single p 1) q ≠ 0 ∧ eqv.symm (Pi.single q 1) p ≠ 0 := by
        by_contra hall; apply one_ne_zero (α := K); rw [← h1]
        exact Finset.sum_eq_zero fun q _ => by
          by_cases hq : eqv (Pi.single p 1) q = 0
          · simp [hq]
          · have hq' : eqv.symm (Pi.single q 1) p = 0 :=
              Classical.not_not.mp fun h => hall ⟨q, hq, h⟩
            simp [hq']
      rcases hnz with ⟨q, hq1, hq2⟩
      have o1 := (btStrHom_laws K T h₁ h₂ eqv.toLinearMap).2.2.2.2.2 p q hq1
      have o2 := (btStrHom_laws K T h₂ h₁ eqv.symm.toLinearMap).2.2.2.2.2 q p hq2
      have hLa : btLArm s₁.2 p.1 = btLArm s₂.2 q.1 := hL_anti o1.1 o2.1
      have hRa : btRArm s₁.2 p.1 = btRArm s₂.2 q.1 := hR_anti o1.2 o2.2
      have hbs : s₁.2 = s₂.2 := by
        have hcat : ∀ (bs : List Bool) k, (btLArm bs k).reverse ++ btRArm bs k = bs :=
          fun bs k => by simp [btLArm, btRArm, List.take_append_drop]
        rw [← hcat s₁.2 p.1, hLa, hRa, hcat]
      have hpq : p.1 = q.1 := by
        have := congrArg List.length hLa
        simp only [btLArm, List.length_reverse, List.length_take,
          min_eq_left (by omega : p.1 ≤ s₁.2.length),
          min_eq_left (by omega : q.1 ≤ s₂.2.length)] at this
        exact this
      have hds : btDarts T s₁.1 s₁.2 p.1 = btDarts T s₂.1 s₂.2 q.1 :=
        (btStrHom_laws K T h₁ h₂ eqv.toLinearMap).1 p q hq1
      rw [← hpq, ← hbs] at hds
      have hback : ∀ (d₁ d₂ : T.tree.Dart) (bs : List Bool) k, k ≤ bs.length →
          btDarts T d₁ bs k = btDarts T d₂ bs k → d₁ = d₂ := by
        intro d₁ d₂ bs; induction bs generalizing d₁ d₂ with
        | nil => intro k hk h; cases k with | zero => exact h | succ _ => cases hk
        | cons b bs ih =>
          intro k hk h; cases k with
          | zero => exact h
          | succ k =>
            have := ih _ _ k (Nat.le_of_succ_le_succ hk) h
            simpa [(btStep_spec T _ b).1] using congrArg (fun x => btStepInv T x b) this
      exact Prod.ext (hback s₁.1 s₂.1 s₁.2 p.1 (by omega) hds) hbs
  -- 3. `btProj j ≄ M(s)` (since `btSoc j` annihilates `M(s)` but fixes `btE j` as `btSoc j ≠ 0`):
  have hni_ps : ∀ (j : Fin T.numEdges) (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs
      ¬ Nonempty (btProj K T j ≃ₗ[Alg] btStrSpace K s) := fun j s hs ⟨eqv⟩ => by
    let _ := btStrModInst K T s hs
    have hval := btValency_spec T
    rcases btRel_basic K T with ⟨hidem, _, _, _, _, _, _, _, hadd, hcsoc, _, _⟩
    have hkill : btSoc K T j • eqv ⟨btE K T j, ⟨btE K T j, hidem j⟩⟩ = 0 := by
      let d := btD0s T j
      have hd_idx : btDIdx T d = j := (btDIdx_spec T d).2.1 j
      have hsoc_eq : btSoc K T j = btCyc K T (T.valency d.fst) d := by
        rw [← hd_idx, hcsoc d]
      rw [hsoc_eq]
      have hv0 := (hval.2.1 d.fst).2.2
      have hcol : btColor T d.fst = false := (btD0s_spec T).1 j
      -- Induct on `k`: `(btCyc k ((btPrev)^[k] d) • w) q` shifts backward along `k` `false` steps,
      -- so at `k = val d.fst` it vanishes by `hs.2`.
      have hcyc_act : ∀ k (d' : T.tree.Dart), d'.fst = d.fst →
          ∀ (w : btStrSpace K s) (q : Fin (s.2.length + 1)),
            (btCyc K T k d' • w) q ≠ 0 →
            ∃ hkq : k ≤ q.1, ∀ t (ht : t < k),
              s.2[q.1 - k + t]'(by have := q.2; omega) = false ∧
              (btDarts T s.1 s.2 (q.1 - k + t)).fst = d.fst := by
        intro k; induction k with
        | zero => intro _ _ _ _ _; exact ⟨Nat.zero_le _, fun _ h => by omega⟩
        | succ k ih =>
          intro d' hdf w q hnz
          rw [show k + 1 = 1 + k by omega, hadd 1 k d', mul_smul] at hnz
          have h1 : btCyc K T 1 d' = btA K T d' := by
            dsimp only [btCyc, brauerCyclePath]; rw [map_mul]
            have h0 := (btRel_basic K T).2.2.2.2.1 d'
            simp only [btE, btDIdx, (btEdgeEquiv T).apply_symm_apply] at h0
            exact h0
          rw [h1, (btStrAct_gen K T s hs).2.1 d' _ q (hdf ▸ hcol)] at hnz
          by_cases hq0 : 0 < q.1
          · rw [dif_pos hq0] at hnz
            by_cases hcond : s.2[q.1 - 1]'(by omega) = false ∧ d' = btDarts T s.1 s.2 q.1
            · rw [if_pos hcond] at hnz
              rcases ih (T.nextDart d') ((hval.2.2.1 d' 1).1.trans hdf) w ⟨q.1 - 1, by omega⟩ hnz
                with ⟨hkle, hall⟩
              have hkle' : k ≤ q.1 - 1 := hkle
              refine ⟨by omega, fun t ht => ?_⟩
              by_cases htk : t < k
              · rcases hall t htk with ⟨ha1, ha2⟩
                have hidx : q.1 - (k + 1) + t = q.1 - 1 - k + t := by omega
                exact ⟨(getElem_congr_idx hidx).trans ha1, hidx.symm ▸ ha2⟩
              · have hte : t = k := by omega
                have hidx : q.1 - (k + 1) + t = q.1 - 1 := by omega
                refine ⟨(getElem_congr_idx hidx).trans hcond.1, ?_⟩
                have hst := (btDarts_basic T).2.1 s.1 s.2 (q.1 - 1) (by omega)
                rw [hcond.1, show q.1 - 1 + 1 = q.1 by omega, ← hcond.2] at hst
                simpa [hidx] using (congrArg (fun z : T.tree.Dart => z.fst)
                  ((congrArg T.nextDart hst).trans (btNext_prev T _))).symm.trans hdf
            · rw [if_neg hcond] at hnz; exact absurd rfl hnz
          · rw [dif_neg hq0] at hnz; exact absurd rfl hnz
      ext q; by_contra hnz
      rcases hcyc_act (T.valency d.fst) d rfl _ q hnz with ⟨hkle, hall⟩
      have hbad := hs.2 (q.1 - T.valency d.fst) (T.valency d.fst) false hv0 (by omega)
        (fun t ht => (hall t ht).1)
      have hf0 : (btDarts T s.1 s.2 (q.1 - T.valency d.fst)).fst = d.fst := by
        simpa only [add_zero] using (hall 0 hv0).2
      dsimp only [btRunVert] at hbad; simp only [Bool.false_eq_true, ↓reduceIte, hf0] at hbad
      exact Nat.lt_irrefl _ hbad
    have hsm := eqv.map_smul (btSoc K T j) ⟨btE K T j, ⟨btE K T j, hidem j⟩⟩
    rw [hkill] at hsm
    have hsoc_ne : btSoc K T j ≠ 0 := fun h0 => one_ne_zero (α := K) (by
      have := congrArg (fun x => (btBasis K T).repr x (Sum.inr (Sum.inr j))) h0
      have hb : btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) :=
        (btBasis_apply K T (Sum.inr (Sum.inr j))).symm
      rw [hb, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply]
        at this
      exact this)
    have hse : btSoc K T j * btE K T j = btSoc K T j :=
      (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl
    have h0sub : btSoc K T j • (⟨btE K T j, ⟨btE K T j, hidem j⟩⟩ : btProj K T j) = 0 :=
      eqv.injective (hsm.trans (map_zero _).symm)
    have h0val : btSoc K T j * btE K T j = 0 := congrArg Subtype.val h0sub
    exact hsoc_ne (hse.symm.trans h0val)
  -- 4. Every `M(s)` has a nonzero `B`-hom to `btProj j` (via a `kLe`-maximum = local socle `p`.):
  have hnz_p : ∀ (s : BTStr T) (hs : btValid T s),
      let _ := btStrModInst K T s hs
      ∃ (j : Fin T.numEdges) (f : btStrSpace K s →ₗ[Alg] btProj K T j), f ≠ 0 := fun s hs => by
    let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
    -- `p = btLeadRun true s.2` is a local top: `p > 0 → s.2[p-1] = true` and `p < n → s.2[p] =
    -- false`.
    rcases btLeadRun_spec true s.2 with ⟨hle, hall_t, hnx_f, _⟩
    let p : Fin (s.2.length + 1) := ⟨btLeadRun true s.2, by omega⟩
    have hpL : ∀ hp : 0 < p.1, s.2[p.1 - 1]'(by have := p.2; omega) = true :=
      fun hp => hall_t (p.1 - 1) (Nat.sub_lt hp Nat.one_pos)
    have hpR : ∀ hp : p.1 < s.2.length, s.2[p.1]'hp = false := fun hp => hnx_f hp
    let j := btDIdx T (btDarts T s.1 s.2 p.1)
    have hdj : btD0s T j = btDarts T s.1 s.2 p.1 :=
      (btDIdx_spec T _).2.2.2 (((btDarts_basic T).1 _ _ _).trans hs.1)
    let socP : btProj K T j := ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩
    let fK : btStrSpace K s →ₗ[K] btProj K T j :=
      { toFun := fun v => v p • socP
        map_add' := fun _ _ => by simp [add_smul]
        map_smul' := fun _ _ => by simp [mul_smul] }
    rcases btRel_basic K T with ⟨_, _, _, _, _, _, _, _, _, _, hAsoc, _⟩
    rcases (btStrAct_gen K T s hs).2.2.2 fK ⟨fun j' v => by
      apply Subtype.ext
      change ((btE K T j' • v) p) • btSoc K T j = btE K T j' * (v p • btSoc K T j)
      rw [(btStrAct_gen K T s hs).1, mul_smul_comm]
      by_cases hjj : j' = j
      · subst hjj; rw [hdj, if_pos rfl]
        have he1 : btE K T j * btSoc K T j = btSoc K T j :=
          (btE_mul_bVec K T j (Sum.inr (Sum.inr j))).1 rfl
        rw [he1]
      · have hne : btDarts T s.1 s.2 p.1 ≠ btD0s T j' :=
          fun he => hjj ((btD0s_spec T).2.1 (he.symm.trans hdj.symm))
        have he0 : btE K T j' * btSoc K T j = 0 :=
          (btE_mul_bVec K T j' (Sum.inr (Sum.inr j))).2 hjj
        rw [if_neg hne, zero_smul, he0, smul_zero],
      fun d v => by
        apply Subtype.ext
        change ((btA K T d • v) p) • btSoc K T j = btA K T d * (v p • btSoc K T j)
        rw [mul_smul_comm, (hAsoc j d).1, smul_zero]
        cases hc : btColor T d.fst
        · rw [(btStrAct_gen K T s hs).2.1 d v p hc]
          split_ifs with h1 h2
          · -- Wait: `p` is a local TOP for `fK`. Use `hex_minmax.1` (kLe-MINIMUM = local top).
            exact absurd h2.1 (by simp [hpL h1])
          · simp
          · simp
        · rw [(btStrAct_gen K T s hs).2.2.1 d v p hc]
          split_ifs with h1 h2
          · exact absurd h2.1 (by simp [hpR h1])
          · simp
          · simp⟩ with ⟨g, hg⟩
    refine ⟨j, g, fun h0 => ?_⟩
    have := congrArg Subtype.val (LinearMap.congr_fun h0 (Pi.single p 1))
    rw [hg] at this; dsimp [fK, socP] at this; simp only [Pi.single_eq_same, one_smul] at this
    have hb := congrArg (fun x => (btBasis K T).repr x (Sum.inr (Sum.inr j))) this
    rw [show btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) from
      (btBasis_apply K T (Sum.inr (Sum.inr j))).symm, Module.Basis.repr_self,
          Finsupp.single_eq_same,
      map_zero, Finsupp.zero_apply] at hb
    exact one_ne_zero (α := K) hb
  exact ⟨hsp, hni, hni_ps, hnz_p⟩

/-! ### 7D.3. Canonical AR mesh maps and closed-form Krause radical factorization -/

lemma btFRAux (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hru : btRightUp T s = some s') :
    let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
    ∃ f : btStrSpace K s →ₗ[BrauerTreeAlgebra K T] btStrSpace K s',
      ∀ v (q : Fin (s'.2.length + 1)),
        f v q = if hq : q.1 ≤ s.2.length then v ⟨q.1, Nat.lt_succ_of_le hq⟩ else 0 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
  let _ := btStrMod_tower K T s hs; let _ := btStrMod_tower K T s' hs'
  let fK : btStrSpace K s →ₗ[K] btStrSpace K s' :=
    { toFun := fun v q => if hq : q.1 ≤ s.2.length then v ⟨q.1, by omega⟩ else 0
      map_add' := fun v w => funext fun q => by dsimp; split_ifs <;> simp
      map_smul' := fun c v => funext fun q => by dsimp; split_ifs <;> simp }
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, _, _⟩
  rcases btStrAct_gen K T s hs with ⟨hE, hAf, hAt, hmk⟩
  rcases btStrAct_gen K T s' hs' with ⟨hE', hAf', hAt', _⟩
  -- Unpack the two branches of `btRightUp T s = some s'` (prefix inclusion vs prefix truncation):
  dsimp only [btRightUp] at hru
  set kt := btTailRun true s.2
  set dn := btDarts T s.1 s.2 s.2.length
  have hlin : (∀ j v, fK (btE K T j • v) = btE K T j • fK v) ∧
      (∀ d v, fK (btA K T d • v) = btA K T d • fK v) := by
    by_cases hadd : kt + 1 < T.valency dn.snd
    · rw [if_pos hadd] at hru; injection hru with hs'; subst hs'
      have hd_eq : ∀ k ≤ s.2.length,
          btDarts T s.1 (s.2 ++ true :: List.replicate
            (T.valency (btStep T (btDarts T s.1 s.2 s.2.length) true).fst - 1) false) k =
          btDarts T s.1 s.2 k :=
        fun k hk => hd_ap1 _ _ _ k hk
      refine ⟨fun j v => funext fun q => ?_, fun d v => funext fun q => ?_⟩
      · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hE']
        by_cases hq : q.1 ≤ s.2.length
        · rw [dif_pos hq, hE, hd_eq q.1 hq]; split_ifs <;> rfl
        · rw [dif_neg hq]; split_ifs <;> rfl
      · cases hc : btColor T d.fst
        · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hAf' d _ q hc]
          by_cases hq : q.1 ≤ s.2.length
          · rw [dif_pos hq, hAf d v ⟨q.1, Nat.lt_succ_of_le hq⟩ hc]
            by_cases hq0 : 0 < q.1
            · rw [dif_pos hq0, dif_pos hq0, List.getElem_append_left (by omega), hd_eq q.1 hq,
                dif_pos (by omega)]
            · rw [dif_neg hq0, dif_neg hq0]
          · rw [dif_neg hq]
            by_cases hq0 : 0 < q.1
            · rw [dif_pos hq0]
              by_cases h1 : q.1 = s.2.length + 1
              · have hgt : (s.2 ++ true :: List.replicate (T.valency (btStep T dn true).fst - 1)
                    false)[q.1 - 1]'(by have := q.2; simp at this ⊢; omega) = true := by
                  have h0 : (s.2 ++ true :: List.replicate (T.valency (btStep T dn true).fst - 1)
                      false)[s.2.length]'(by simp) = true := by
                    rw [List.getElem_append_right le_rfl]; simp
                  exact (getElem_congr_idx (show q.1 - 1 = s.2.length by rw [h1]; rfl)).trans h0
                simp [hgt]
              · rw [dif_neg (by omega : ¬ q.1 - 1 ≤ s.2.length), ite_self]
            · rw [dif_neg hq0]
        · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hAt' d _ q hc]
          by_cases hq : q.1 ≤ s.2.length
          · rw [dif_pos hq, hAt d v ⟨q.1, Nat.lt_succ_of_le hq⟩ hc]
            by_cases hlt : q.1 < s.2.length
            · have hlt_a : q.1 < (s.2 ++ true :: List.replicate
                  (T.valency (btStep T dn true).fst - 1) false).length := by simp; omega
              rw [dif_pos hlt, dif_pos hlt_a,
                List.getElem_append_left hlt, hd_eq q.1 hq, dif_pos (by omega)]
            · rw [dif_neg hlt]; by_cases hq1 : q.1 < (s.2 ++ true :: List.replicate
                  (T.valency (btStep T dn true).fst - 1) false).length
              · rw [dif_pos hq1, dif_neg (by omega)]; split_ifs <;> rfl
              · rw [dif_neg hq1]
          · rw [dif_neg hq]; by_cases hq1 : q.1 < (s.2 ++ true :: List.replicate
                (T.valency (btStep T dn true).fst - 1) false).length
            · rw [dif_pos hq1, dif_neg (by omega)]; split_ifs <;> rfl
            · rw [dif_neg hq1]
    · rw [if_neg hadd] at hru
      by_cases hkt : kt = s.2.length
      · rw [if_pos hkt] at hru; cases hru
      · rw [if_neg hkt] at hru; injection hru with hs'; subst hs'
        rcases btTailRun_spec true s.2 with ⟨hle_r, _, hnx_r, _⟩
        let nR := s.2.length - 1 - kt
        have hnR_le : nR < s.2.length := by omega
        have hnR_f : s.2[nR]'hnR_le = false := hnx_r (by omega)
        have hlen' : (s.2.take nR).length = nR := List.length_take_of_le (le_of_lt hnR_le)
        have hd_eq : ∀ k ≤ nR, btDarts T s.1 (s.2.take nR) k = btDarts T s.1 s.2 k := fun k hk => by
          have := hd_ap1 s.1 (s.2.take nR) (s.2.drop nR) k (by rw [hlen']; exact hk)
          rw [List.take_append_drop] at this; exact this.symm
        refine ⟨fun j v => funext fun q => ?_, fun d v => funext fun q => ?_⟩
        · have hq : q.1 ≤ nR := Nat.le_of_lt_succ (hlen' ▸ q.2)
          have hqs : q.1 ≤ s.2.length := le_trans hq (le_of_lt hnR_le)
          simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hE', dif_pos hqs, hE]
          rw [hd_eq q.1 hq]
        · have hq : q.1 ≤ nR := Nat.le_of_lt_succ (hlen' ▸ q.2)
          have hqs : q.1 ≤ s.2.length := le_trans hq (le_of_lt hnR_le)
          cases hc : btColor T d.fst
          · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hAf' d _ q hc, dif_pos hqs,
              hAf d v ⟨q.1, Nat.lt_succ_of_le hqs⟩ hc]
            by_cases hq0 : 0 < q.1
            · rw [dif_pos hq0, dif_pos hq0, List.getElem_take, hd_eq q.1 hq, dif_pos (by omega)]
            · rw [dif_neg hq0, dif_neg hq0]
          · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, hAt' d _ q hc, dif_pos hqs,
              hAt d v ⟨q.1, Nat.lt_succ_of_le hqs⟩ hc]
            by_cases hlt : q.1 < (s.2.take nR).length
            · have hlt' : q.1 < nR := hlen' ▸ hlt
              rw [dif_pos hlt, dif_pos (Nat.lt_trans hlt' hnR_le), List.getElem_take,
                hd_eq q.1 hq, dif_pos (by omega)]
            · have hqe : q.1 = nR := by have : ¬ q.1 < nR := hlen' ▸ hlt; omega
              rw [dif_neg hlt, dif_pos (show q.1 < s.2.length by omega)]
              have hgf : s.2[q.1]'(by omega) = false := (getElem_congr_idx hqe).trans hnR_f
              simp [hgf]
  exact ⟨(hmk fK hlin).choose, fun v q => congrFun ((hmk fK hlin).choose_spec v) q⟩

/-- Canonical upward-right irreducible string morphism `s -> s'`. -/
noncomputable def btFR (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hru : btRightUp T s = some s') :
    let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
    btStrSpace K s →ₗ[BrauerTreeAlgebra K T] btStrSpace K s' :=
  (btFRAux K T hs hs' hru).choose

lemma btFR_apply (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hru : btRightUp T s = some s')
    (v : btStrSpace K s) (q : Fin (s'.2.length + 1)) :
    btFR K T hs hs' hru v q =
      if hq : q.1 ≤ s.2.length then v ⟨q.1, Nat.lt_succ_of_le hq⟩ else 0 :=
  (btFRAux K T hs hs' hru).choose_spec v q

lemma btFLAux (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hld : btLeftDown T s = some s') :
    let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
    ∃ f : btStrSpace K s →ₗ[BrauerTreeAlgebra K T] btStrSpace K s',
      ∀ v (q : Fin (s'.2.length + 1)), f v q =
        if hdel : s'.2.length < s.2.length then
          v ⟨s.2.length - s'.2.length + q.1, by have := q.2; omega⟩
        else if hq : s'.2.length - s.2.length ≤ q.1 then
          v ⟨q.1 - (s'.2.length - s.2.length), by have := q.2; omega⟩
        else 0 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
  let _ := btStrMod_tower K T s hs; let _ := btStrMod_tower K T s' hs'
  let fK : btStrSpace K s →ₗ[K] btStrSpace K s' :=
    { toFun := fun v q =>
        if hdel : s'.2.length < s.2.length then
          v ⟨s.2.length - s'.2.length + q.1, by omega⟩
        else if hq : s'.2.length - s.2.length ≤ q.1 then
          v ⟨q.1 - (s'.2.length - s.2.length), by omega⟩
        else 0
      map_add' := fun v w => funext fun q => by dsimp; split_ifs <;> simp
      map_smul' := fun c v => funext fun q => by dsimp; split_ifs <;> simp }
  let fK_fn : ∀ (t : BTStr T), btStrSpace K s → Fin (t.2.length + 1) → K := fun t v q =>
    if hdel : t.2.length < s.2.length then
      v ⟨s.2.length - t.2.length + q.1, by omega⟩
    else if hq : t.2.length - s.2.length ≤ q.1 then
      v ⟨q.1 - (t.2.length - s.2.length), by omega⟩
    else 0
  have hfK_eq : ∀ v, (fK v : btStrSpace K s') = fK_fn s' v := fun _ => rfl
  rcases btDarts_basic T with ⟨_, _, _, hd_ap2, hd_rep⟩
  rcases btStrAct_gen K T s hs with ⟨hE, hAf, hAt, hmk⟩
  rcases btStrAct_gen K T s' hs' with ⟨hE', hAf', hAt', _⟩
  dsimp only [btLeftDown] at hld
  set kf := btLeadRun false s.2
  have hlin : (∀ j v, fK (btE K T j • v) = btE K T j • fK v) ∧
      (∀ d v, fK (btA K T d • v) = btA K T d • fK v) := by
    by_cases hdel0 : kf + 1 = T.valency s.1.fst
    · rw [if_pos hdel0] at hld
      by_cases hkf : kf = s.2.length
      · rw [if_pos hkf] at hld; cases hld
      · rw [if_neg hkf] at hld; injection hld with hs'; subst hs'
        rcases btLeadRun_spec false s.2 with ⟨hle, _, hnx, _⟩
        have hkf_lt : kf < s.2.length := by omega
        have hkf_t : s.2[kf]'hkf_lt = true := hnx hkf_lt
        have hlt : (s.2.drop (kf + 1)).length < s.2.length := by simp; omega
        have hoff : s.2.length - (s.2.drop (kf + 1)).length = kf + 1 := by simp; omega
        have hd_eq : ∀ k, btDarts T (btDarts T s.1 s.2 (kf + 1)) (s.2.drop (kf + 1)) k =
            btDarts T s.1 s.2 (kf + 1 + k) := fun k => by
          have h1 := hd_ap2 s.1 (s.2.take (kf + 1)) (s.2.drop (kf + 1)) k
          have h2 : btDarts T s.1 (s.2.take (kf + 1)) (kf + 1) = btDarts T s.1 s.2 (kf + 1) := by
            have := (btDarts_basic T).2.2.1 s.1 (s.2.take (kf + 1)) (s.2.drop (kf + 1)) (kf + 1)
              (by rw [List.length_take_of_le (by omega)])
            rw [List.take_append_drop] at this; exact this.symm
          rw [List.take_append_drop, List.length_take_of_le (by omega), h2] at h1
          exact h1.symm
        refine ⟨fun j v => funext fun q => ?_, fun d v => funext fun q => ?_⟩
        · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt, hoff, hE', hE, hd_eq]
        · cases hc : btColor T d.fst
          · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt, hoff, hAf' d _ q hc,
              hAf d v _ hc]
            by_cases hq0 : 0 < q.1
            · rw [dif_pos hq0, dif_pos (by omega)]
              simp only [List.getElem_drop, hd_eq]
              have hidx : kf + 1 + q.1 - 1 = kf + 1 + (q.1 - 1) := by omega
              have hgb : s.2[kf + 1 + q.1 - 1]'(by have := q.2; simp at this; omega) =
                  s.2[kf + 1 + (q.1 - 1)]'(by have := q.2; simp at this; omega) :=
                getElem_congr_idx hidx
              rw [hgb]; split_ifs; exacts [congrArg v (Fin.ext hidx), rfl]
            · have hqe : q.1 = 0 := by omega
              rw [dif_neg hq0, dif_pos (by omega)]
              simp [hqe, hkf_t]
          · simp only [fK, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt, hoff, hAt' d _ q hc,
              hAt d v _ hc]
            have hll : (s.2.drop (kf + 1)).length = s.2.length - (kf + 1) := List.length_drop
            by_cases hq1 : q.1 < (s.2.drop (kf + 1)).length
            · have hq1' : kf + 1 + q.1 < s.2.length := by
                have : q.1 < s.2.length - (kf + 1) := hll ▸ hq1; omega
              rw [dif_pos hq1, dif_pos hq1']
              simp [List.getElem_drop, hd_eq, Nat.add_assoc]
            · have hq1' : ¬ kf + 1 + q.1 < s.2.length := by
                have : ¬ q.1 < s.2.length - (kf + 1) := hll ▸ hq1; omega
              rw [dif_neg hq1, dif_neg hq1']
    · rw [if_neg hdel0] at hld; injection hld with hs'
      simp only [hfK_eq]; subst hs'
      set dp := btStepInv T s.1 false
      set v₁ := T.valency dp.snd
      have hv1 : 1 ≤ v₁ := ((btValency_spec T).2.1 dp.snd).2.2
      set bs' := List.replicate (v₁ - 1) true ++ false :: s.2
      have hlen' : bs'.length = v₁ + s.2.length := by simp [bs']; omega
      have hnlt : ¬ bs'.length < s.2.length := by omega
      have hoff : bs'.length - s.2.length = v₁ := by omega
      have hst_it : ∀ r (x : T.tree.Dart),
          (fun y => btStep T y true)^[r] ((fun y => btStepInv T y true)^[r] x) = x := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
            (btStep_spec T _ true).2.1, ih]
      have hd_eq : ∀ k, btDarts T ((fun x => btStepInv T x true)^[v₁ - 1] dp) bs' (v₁ + k) =
          btDarts T s.1 s.2 k := fun k => by
        have h1 := hd_ap2 ((fun x => btStepInv T x true)^[v₁ - 1] dp)
          (List.replicate (v₁ - 1) true) (false :: s.2) (k + 1)
        simp only [List.length_replicate, hd_rep, hst_it] at h1
        rw [show v₁ - 1 + (k + 1) = v₁ + k by omega] at h1
        exact h1.trans (by simp [btDarts, dp, (btStep_spec T s.1 false).2.1])
      have hfK' : ∀ w (r : Fin (bs'.length + 1)),
          fK_fn ((fun x => btStepInv T x true)^[v₁ - 1] dp, bs') w r =
            if hr : v₁ ≤ r.1 then w ⟨r.1 - v₁, by have := r.2; omega⟩ else 0 := fun w r => by
        dsimp only [fK_fn]; rw [dif_neg hnlt]
        by_cases hr : v₁ ≤ r.1
        · rw [dif_pos (hoff.symm ▸ hr), dif_pos hr]
          exact congrArg w (Fin.ext (by dsimp only; omega))
        · rw [dif_neg (hoff.symm ▸ hr), dif_neg hr]
      refine ⟨fun j v => funext fun q => ?_, fun d v => funext fun q => ?_⟩
      · have hq2 : q.1 < bs'.length + 1 := q.2; rw [hfK', hE', hfK']
        by_cases hq : v₁ ≤ q.1
        · rw [dif_pos hq, hE, ← hd_eq (q.1 - v₁), show v₁ + (q.1 - v₁) = q.1 by omega]
          split_ifs <;> rfl
        · rw [dif_neg hq]; split_ifs <;> rfl
      · have hq2 : q.1 < bs'.length + 1 := q.2
        cases hc : btColor T d.fst
        · rw [hfK', hAf' d _ q hc]
          by_cases hq : v₁ ≤ q.1
          · rw [dif_pos hq, dif_pos (by omega : 0 < q.1), hAf d v ⟨q.1 - v₁, by omega⟩ hc, hfK']
            by_cases hgt : v₁ < q.1
            · rw [dif_pos (by dsimp only; omega), dif_pos (by dsimp only; omega)]
              have hgb : bs'[q.1 - 1]'(by omega) = s.2[q.1 - v₁ - 1]'(by omega) := by
                dsimp only [bs']; rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_replicate]
                exact (getElem_congr_idx (show q.1 - 1 - (v₁ - 1) = (q.1 - v₁ - 1) + 1 by
                  omega)).trans (by simp only [List.getElem_cons_succ])
              rw [hgb, ← hd_eq (q.1 - v₁), show v₁ + (q.1 - v₁) = q.1 by omega]
              split_ifs; exacts [congrArg v (Fin.ext (by dsimp only; omega)), rfl]
            · rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
              split_ifs <;> rfl
          · rw [dif_neg hq]; by_cases hq0 : 0 < q.1
            · rw [dif_pos hq0, hfK', dif_neg (by dsimp only; omega)]; split_ifs <;> rfl
            · rw [dif_neg hq0]
        · rw [hfK', hAt' d _ q hc]
          by_cases hq : v₁ ≤ q.1
          · rw [dif_pos hq, hAt d v ⟨q.1 - v₁, by omega⟩ hc]
            by_cases hq1 : q.1 < bs'.length
            · rw [dif_pos hq1, dif_pos (by dsimp only; omega), hfK',
                dif_pos (by dsimp only; omega)]
              have hgb : bs'[q.1]'hq1 = s.2[q.1 - v₁]'(by omega) := by
                dsimp only [bs']; rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_replicate]
                exact (getElem_congr_idx (show q.1 - (v₁ - 1) = (q.1 - v₁) + 1 by
                  omega)).trans (by simp only [List.getElem_cons_succ])
              rw [hgb, ← hd_eq (q.1 - v₁), show v₁ + (q.1 - v₁) = q.1 by omega]
              split_ifs; exacts [congrArg v (Fin.ext (by dsimp only; omega)), rfl]
            · rw [dif_neg hq1, dif_neg (by dsimp only; omega)]
          · rw [dif_neg hq]; by_cases hq1 : q.1 < bs'.length
            · rw [dif_pos hq1, hfK']
              by_cases hqe : q.1 + 1 = v₁
              · have hgb : bs'[q.1]'hq1 = false := by
                  dsimp only [bs']; rw [List.getElem_append_right (by simp; omega)]
                  simp [show q.1 - (v₁ - 1) = 0 by omega]
                rw [if_neg fun h => Bool.false_ne_true (hgb.symm.trans h.1)]
              · rw [dif_neg (by dsimp only; omega)]; split_ifs <;> rfl
            · rw [dif_neg hq1]
  exact ⟨(hmk fK hlin).choose, fun v q => congrFun ((hmk fK hlin).choose_spec v) q⟩

/-- Canonical downward-left irreducible string morphism `s -> s'`. -/
noncomputable def btFL (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hld : btLeftDown T s = some s') :
    let _ := btStrModInst K T s hs; let _ := btStrModInst K T s' hs'
    btStrSpace K s →ₗ[BrauerTreeAlgebra K T] btStrSpace K s' :=
  (btFLAux K T hs hs' hld).choose

lemma btFL_apply (K : Type u) [Field K] (T : BrauerTree) {s s' : BTStr T}
    (hs : btValid T s) (hs' : btValid T s') (hld : btLeftDown T s = some s')
    (v : btStrSpace K s) (q : Fin (s'.2.length + 1)) :
    btFL K T hs hs' hld v q =
      if hdel : s'.2.length < s.2.length then
        v ⟨s.2.length - s'.2.length + q.1, by have := q.2; omega⟩
      else if hq : s'.2.length - s.2.length ≤ q.1 then
        v ⟨q.1 - (s'.2.length - s.2.length), by have := q.2; omega⟩
      else 0 :=
  (btFLAux K T hs hs' hld).choose_spec v q

/-- Explicit radical inclusion `btFP : M(btRadP d_j) →ₗ[B] P_j` and top projection
`btGP : P_j →ₗ[B] M(btTopP d_j)` with `ker(btGP) = K · soc_j`, `range(btFP) = rad(P_j)`, and
exact basis formulas. -/
lemma btProjMesh_spec (K : Type u) [Field K] (T : BrauerTree) (j : Fin T.numEdges)
    (hRad : btValid T (btRadP T (btD0s T j))) (hTop : btValid T (btTopP T (btD0s T j))) :
    let _ := btStrModInst K T _ hRad; let _ := btStrModInst K T _ hTop
    let d := btD0s T j; let v₀ := T.valency d.fst; let v₁ := T.valency d.snd
    ∃ (fP : btStrSpace K (btRadP T d) →ₗ[BrauerTreeAlgebra K T] btProj K T j)
      (gP : btProj K T j →ₗ[BrauerTreeAlgebra K T] btStrSpace K (btTopP T d)),
      Function.Injective fP ∧
      (∀ (x : btStrSpace K (btRadP T d)) (q : Fin ((btTopP T d).2.length + 1)),
        gP (fP x) q =
          if h0 : v₁ ≤ q.1 then x ⟨q.1 - v₁, by
            have hq2 := q.2; simp only [btRadP, btTopP, List.length_append,
              List.length_replicate] at hq2 ⊢
            have := ((btValency_spec T).2.1 d.fst).2.2
            have := ((btValency_spec T).2.1 d.snd).2.2; dsimp [v₀, v₁] at *; omega⟩
          else if h1 : q.1 + 1 < v₁ then
            x ⟨v₀ + q.1, by
              simp only [btRadP, List.length_append, List.length_replicate]
              have := ((btValency_spec T).2.1 d.fst).2.2
              have := ((btValency_spec T).2.1 d.snd).2.2; dsimp [v₀, v₁] at *; omega⟩
          else 0) ∧
      (∀ q : Fin ((btTopP T d).2.length + 1),
        ∃ y : btProj K T j, gP y = Pi.single q 1) ∧
      (∀ y : btProj K T j, (gP y) ⟨v₁ - 1, by
          have := ((btValency_spec T).2.1 d.fst).2.2
          have := ((btValency_spec T).2.1 d.snd).2.2
          dsimp [btTopP]; simp; omega⟩ = 0 →
        ∃ x : btStrSpace K (btRadP T d), fP x = y) ∧
      (∀ y : btProj K T j, gP y = 0 →
        ∃ c : K, y = c • ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let d := btD0s T j; let v₀ := T.valency d.fst; let v₁ := T.valency d.snd
  have hval := btValency_spec T
  have hv0 : 1 ≤ v₀ := (hval.2.1 d.fst).2.2; have hv1 : 1 ≤ v₁ := (hval.2.1 d.snd).2.2
  have hd_col : btColor T d.fst = false := (btD0s_spec T).1 j
  have hds_col : btColor T d.symm.fst = true := by
    have h1 : btColor T d.symm.fst = !btColor T d.fst := btColor_adj T d.adj
    rw [h1, hd_col]; rfl
  have hd_idx : btDIdx T d = j := (btDIdx_spec T d).2.1 j
  have hds_idx : btDIdx T d.symm = j := (btDIdx_spec T d).1.trans hd_idx
  let _ := btStrModInst K T _ hRad; let _ := btStrModInst K T _ hTop
  let _ := btStrMod_tower K T _ hRad; let _ := btStrMod_tower K T _ hTop
  rcases btRel_basic K T with ⟨hidem, _, _, _, htgt, _, _, hA0, hadd, hcsoc, hAsoc, _⟩
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  have hnp_it : ∀ k (x : T.tree.Dart), (T.nextDart)^[k] ((btPrev T)^[k] x) = x := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', btNext_prev, ih]
  have hcyc1 : ∀ x : T.tree.Dart, btCyc K T 1 x = btA K T x := fun x => by
    dsimp only [btCyc, brauerCyclePath]; rw [map_mul]
    have h0 := htgt x; simp only [btE, btDIdx, (btEdgeEquiv T).apply_symm_apply] at h0
    exact h0
  -- Basis elements of `btProj K T j`:
  have hc_mem : ∀ (k : ℕ) (x : T.tree.Dart), btDIdx T x = j →
      ∃ a : Alg, a * btE K T j = btCyc K T k ((btPrev T)^[k] x) := fun k x hx => by
    refine ⟨btCyc K T k ((btPrev T)^[k] x), ?_⟩
    rcases k with _ | k
    · have he : btCyc K T 0 x = btE K T j := by
        dsimp only [btCyc, brauerCyclePath, btE]; rw [← hx]
        simp [btDIdx, (btEdgeEquiv T).apply_symm_apply]
      change btCyc K T 0 x * btE K T j = btCyc K T 0 x; rw [he]; exact hidem j
    · have hnx : (T.nextDart)^[k] ((btPrev T)^[k + 1] x) = btPrev T x := by
        rw [Function.iterate_succ_apply, hnp_it k]
      rw [hadd k 1, hcyc1, hnx, mul_assoc]
      have ht := htgt (btPrev T x)
      rw [btNext_prev, hx] at ht
      change _ * (btA K T (btPrev T x) * btE K T j) = _
      rw [ht]
  let socP : btProj K T j := ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩
  let eP : btProj K T j := ⟨btE K T j, ⟨btE K T j, hidem j⟩⟩
  have hlenR : (btRadP T d).2.length = v₀ - 1 + (v₁ - 1) := by simp [btRadP, v₀, v₁]
  have hlenT : (btTopP T d).2.length = v₁ - 1 + (v₀ - 1) := by simp [btTopP, v₀, v₁]
  have hgetT_L : ∀ (idx : ℕ) (h1 : idx < (btTopP T d).2.length), idx < v₁ - 1 →
      (btTopP T d).2[idx]'h1 = true := fun idx _ hlt => by
    have hlt' : idx < (List.replicate (T.valency d.snd - 1) true).length := by
      rw [List.length_replicate]; exact hlt
    simp only [btTopP, List.getElem_append_left hlt', List.getElem_replicate]
  have hgetR_L : ∀ (idx : ℕ) (h1 : idx < (btRadP T d).2.length), idx < v₀ - 1 →
      (btRadP T d).2[idx]'h1 = false := fun idx _ hlt => by
    have hlt' : idx < (List.replicate (T.valency d.fst - 1) false).length := by
      rw [List.length_replicate]; exact hlt
    simp only [btRadP, List.getElem_append_left hlt', List.getElem_replicate]
  have hgetR_R : ∀ (idx : ℕ) (h1 : idx < (btRadP T d).2.length), v₀ - 1 ≤ idx →
      (btRadP T d).2[idx]'h1 = true := fun idx _ hge => by
    have hge' : (List.replicate (T.valency d.fst - 1) false).length ≤ idx := by
      rw [List.length_replicate]; exact hge
    simp only [btRadP, List.getElem_append_right hge', List.getElem_replicate]
  -- Define `gP : btProj K T j →ₗ[Alg] M(btTopP d)` by `y ↦ y.1 • Pi.single ⟨v₁ - 1, _⟩ 1`.
  let qTop : Fin ((btTopP T d).2.length + 1) := ⟨v₁ - 1, by rw [hlenT]; omega⟩
  let gP : btProj K T j →ₗ[Alg] btStrSpace K (btTopP T d) :=
    { toFun := fun y => y.1 • Pi.single qTop 1
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun r y => mul_smul r y.1 _ }
  -- Darts of `btTopP d` and `btRadP d`:
  have hst_it : ∀ r (x : T.tree.Dart),
      (fun y => btStep T y true)^[r] ((fun y => btStepInv T y true)^[r] x) = x := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        (btStep_spec T _ true).2.1, ih]
  have hdsT_R : ∀ k ≤ v₀ - 1, btDarts T (btTopP T d).1 (btTopP T d).2 (v₁ - 1 + k) =
      (btPrev T)^[k] d := fun k hk => by
    have h1 := hd_ap2 (btTopP T d).1 (List.replicate (v₁ - 1) true)
      (List.replicate (v₀ - 1) false) k
    simp only [List.length_replicate, hd_rep] at h1
    change btDarts T _ (btTopP T d).2 _ = _ at h1
    rw [h1, show (fun x => btStep T x true)^[v₁ - 1] (btTopP T d).1 = d from hst_it _ d]
    have : ∀ r ≤ v₀ - 1, btDarts T d (List.replicate (v₀ - 1) false) r = (btPrev T)^[r] d := by
      intro r hr
      have hc : List.replicate r false ++ List.replicate (v₀ - 1 - r) false =
          List.replicate (v₀ - 1) false := by rw [← List.replicate_add]; congr 1; omega
      rw [← hc, hd_ap1 d (List.replicate r false) (List.replicate (v₀ - 1 - r) false) r
        (by simp), hd_rep]
      clear hc hr
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr]; rfl
    exact this k hk
  have hdsT_L : ∀ k ≤ v₁ - 1, (btDarts T (btTopP T d).1 (btTopP T d).2 (v₁ - 1 - k)).symm =
      (btPrev T)^[k] d.symm := fun k hk => by
    induction k with
    | zero => simpa using congrArg SimpleGraph.Dart.symm (hdsT_R 0 (Nat.zero_le _))
    | succ k ih =>
      have hst := hd_step (btTopP T d).1 (btTopP T d).2 (v₁ - 1 - (k + 1)) (by rw [hlenT]; omega)
      have hb : (btTopP T d).2[v₁ - 1 - (k + 1)]'(by rw [hlenT]; omega) = true := by
        exact hgetT_L _ _ (by omega)
      rw [hb, show v₁ - 1 - (k + 1) + 1 = v₁ - 1 - k by omega] at hst
      have := congrArg (fun x : T.tree.Dart => btPrev T x.symm) hst
      simp only [btStep, SimpleGraph.Dart.symm_symm, btPrev_next] at this
      rw [← this, ih (by omega), Function.iterate_succ_apply']
  -- Evaluate `gP` on all basis elements of `btProj K T j`.
  rcases btStrAct_gen K T _ hTop with ⟨hET, hAfT, hAtT, _⟩
  have hgP_e : gP eP = Pi.single qTop 1 := by
    ext q; change (btE K T j • (Pi.single qTop 1 : btStrSpace K (btTopP T d))) q = _
    rw [hET]; by_cases hq : q = qTop
    · subst hq; simp [qTop, show btDarts T (btTopP T d).1 (btTopP T d).2 (v₁ - 1) = d from by
        simpa using hdsT_R 0 (Nat.zero_le _), d]
    · simp [Pi.single_eq_of_ne hq]
  have hgP_c0 : ∀ k (hk : k < v₀),
      btCyc K T k ((btPrev T)^[k] d) • (Pi.single qTop 1 : btStrSpace K (btTopP T d)) =
        Pi.single ⟨v₁ - 1 + k, by
          simp only [btTopP, List.length_append, List.length_replicate]
          have : k < T.valency d.fst := hk; omega⟩
          1 := by
    intro k; induction k with
    | zero =>
      intro _
      have he : btCyc K T 0 d = btE K T j := by
        dsimp only [btCyc, brauerCyclePath, btE]
        rw [← hd_idx]; simp [btDIdx, (btEdgeEquiv T).apply_symm_apply]
      dsimp only [Function.iterate_zero, id_eq]; rw [he]; exact hgP_e
    | succ k ih =>
      intro hk
      have hmul : btCyc K T (k + 1) ((btPrev T)^[k + 1] d) =
          btA K T ((btPrev T)^[k + 1] d) * btCyc K T k ((btPrev T)^[k] d) := by
        have h1 := hadd 1 k ((btPrev T)^[k + 1] d)
        have hnx : T.nextDart ((btPrev T)^[k + 1] d) = (btPrev T)^[k] d := by
          rw [Function.iterate_succ_apply', btNext_prev]
        rw [Nat.add_comm 1 k, hcyc1, Function.iterate_one, hnx] at h1
        exact h1
      have h1 : btCyc K T (k + 1) ((btPrev T)^[k + 1] d) •
          (Pi.single qTop 1 : btStrSpace K (btTopP T d)) =
          btA K T ((btPrev T)^[k + 1] d) • (btCyc K T k ((btPrev T)^[k] d) •
            (Pi.single qTop 1 : btStrSpace K (btTopP T d))) := by
        rw [← mul_smul, ← hmul]
      refine h1.trans ((congrArg (btA K T ((btPrev T)^[k + 1] d) • ·) (ih (by omega))).trans ?_)
      have hpf : ∀ m (x : T.tree.Dart), ((btPrev T)^[m] x).fst = x.fst := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; rw [Function.iterate_succ_apply']; exact ihm x
      have hck : btColor T ((btPrev T)^[k + 1] d).fst = false := by rwa [hpf]
      ext q; rw [hAfT _ _ q hck]
      by_cases hq : q.1 = v₁ - 1 + (k + 1)
      · have hq0 : 0 < q.1 := by omega
        have hqlt : q.1 - 1 < (btTopP T d).2.length :=
          lt_of_lt_of_eq (show q.1 - 1 < v₁ - 1 + (v₀ - 1) by omega) hlenT.symm
        have hb : (btTopP T d).2[q.1 - 1]'hqlt = false := by
          have hge : (List.replicate (T.valency d.snd - 1) true).length ≤ q.1 - 1 := by
            rw [List.length_replicate]; change v₁ - 1 ≤ q.1 - 1; omega
          have hbt_eq : (btTopP T d).2 =
            List.replicate (T.valency d.snd - 1) true ++
              List.replicate (T.valency d.fst - 1) false := rfl
          exact (getElem_congr_coll hbt_eq).trans
            ((List.getElem_append_right hge).trans (by simp only [List.getElem_replicate]))
        have hdq : (btPrev T)^[k + 1] d = btDarts T (btTopP T d).1 (btTopP T d).2 q.1 := by
          rw [hq]; exact (hdsT_R (k + 1) (by omega)).symm
        rw [dif_pos hq0, if_pos ⟨hb, hdq⟩,
          show (⟨q.1 - 1, _⟩ : Fin ((btTopP T d).2.length + 1)) =
            ⟨v₁ - 1 + k, by rw [hlenT]; omega⟩ from Fin.ext (by dsimp; omega),
          Pi.single_eq_same]; symm
        exact (congrArg (Pi.single ⟨v₁ - 1 + (k + 1), by rw [hlenT]; omega⟩ (1 : K))
          (Fin.ext hq : q = _)).trans (Pi.single_eq_same _ _)
      · rw [Pi.single_eq_of_ne (fun h => hq (by
          have h0 := congrArg Fin.val h; dsimp only at h0; omega))]
        split_ifs with u1 u2
        · apply Pi.single_eq_of_ne; intro h
          exact hq (by have h0 : q.1 - 1 = v₁ - 1 + k := congrArg Fin.val h; omega)
        · rfl
        · rfl
  have hgP_c1 : ∀ k, k < v₁ →
      btCyc K T k ((btPrev T)^[k] d.symm) • (Pi.single qTop 1 : btStrSpace K (btTopP T d)) =
        Pi.single ⟨v₁ - 1 - k, by rw [hlenT]; omega⟩ 1 := by
    intro k; induction k with
    | zero =>
      intro _
      have he : btCyc K T 0 d.symm = btE K T j := by
        dsimp only [btCyc, brauerCyclePath, btE]
        rw [← hds_idx]; simp [btDIdx, (btEdgeEquiv T).apply_symm_apply]
      dsimp only [Function.iterate_zero, id_eq]; rw [he]; exact hgP_e
    | succ k ih =>
      intro hk; rw [show k + 1 = 1 + k by omega, hadd 1 k, hcyc1, Function.iterate_one,
        show T.nextDart ((btPrev T)^[1 + k] d.symm) = (btPrev T)^[k] d.symm from by
          rw [Nat.add_comm, Function.iterate_succ_apply', btNext_prev], mul_smul, ih (by omega)]
      have hcf : btColor T ((btPrev T)^[1 + k] d.symm).fst = true := by
        have hf : ∀ r, ((btPrev T)^[r] d.symm).fst = d.symm.fst := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr => rw [Function.iterate_succ_apply']; exact ihr
        rw [hf]; exact hds_col
      ext q; rw [hAtT _ _ q hcf]
      by_cases hq : q.1 = v₁ - 1 - (k + 1)
      · have hq1 : q.1 < (btTopP T d).2.length := by
          simp only [btTopP, List.length_append, List.length_replicate]; dsimp [v₀, v₁] at *; omega
        have hb : (btTopP T d).2[q.1]'hq1 = true := hgetT_L _ _ (by omega)
        have hdq : (btPrev T)^[1 + k] d.symm =
            (btDarts T (btTopP T d).1 (btTopP T d).2 q.1).symm := by
          rw [Nat.add_comm 1 k, hq]; exact (hdsT_L (k + 1) (by omega)).symm
        rw [dif_pos hq1, if_pos ⟨hb, hdq⟩]
        have hv1_lt : v₁ - 1 - k < (btTopP T d).2.length + 1 := by omega
        have hv2_lt : v₁ - 1 - (1 + k) < (btTopP T d).2.length + 1 := by omega
        have he1 : (⟨q.1 + 1, Nat.succ_lt_succ hq1⟩ : Fin ((btTopP T d).2.length + 1)) =
            ⟨v₁ - 1 - k, hv1_lt⟩ :=
          Fin.ext (show q.1 + 1 = v₁ - 1 - k by omega)
        have he2 : q = ⟨v₁ - 1 - (1 + k), hv2_lt⟩ :=
          Fin.ext (show q.1 = v₁ - 1 - (1 + k) by omega)
        rw [he1, he2, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h => hq (by
          have h0 := congrArg Fin.val h; change q.1 = v₁ - 1 - (1 + k) at h0; omega))]
        split_ifs with u1 u2
        · apply Pi.single_eq_of_ne; intro h
          exact hq (by have h0 : q.1 + 1 = v₁ - 1 - k := congrArg Fin.val h; omega)
        · rfl
        · rfl
  have hgP_soc : gP socP = 0 := by
    have hpv : (btPrev T)^[v₀] d = d :=
      (btNextEquiv T).injective.iterate v₀ (by
        change (T.nextDart)^[v₀] _ = (T.nextDart)^[v₀] _
        rw [hnp_it]; exact ((hval.2.2.2 d).1).symm)
    change btSoc K T j • (Pi.single qTop 1 : btStrSpace K (btTopP T d)) = 0
    have hse : btSoc K T j = btCyc K T v₀ ((btPrev T)^[v₀] d) := by
      rw [← hd_idx, ← hcsoc d]; exact congrArg (btCyc K T v₀) hpv.symm
    have hsm : btCyc K T v₀ ((btPrev T)^[v₀] d) =
        btA K T ((btPrev T)^[v₀] d) * btCyc K T (v₀ - 1) ((btPrev T)^[v₀ - 1] d) := by
      have h1 := hadd 1 (v₀ - 1) ((btPrev T)^[v₀] d)
      have hnx : T.nextDart ((btPrev T)^[v₀] d) = (btPrev T)^[v₀ - 1] d := by
        conv_lhs => rw [show v₀ = (v₀ - 1) + 1 by omega]
        rw [Function.iterate_succ_apply', btNext_prev]
      rw [show 1 + (v₀ - 1) = v₀ by omega, hcyc1, Function.iterate_one, hnx] at h1
      exact h1
    have h1 : btSoc K T j • (Pi.single qTop 1 : btStrSpace K (btTopP T d)) =
        btA K T ((btPrev T)^[v₀] d) • (btCyc K T (v₀ - 1) ((btPrev T)^[v₀ - 1] d) •
          (Pi.single qTop 1 : btStrSpace K (btTopP T d))) := by
      rw [← mul_smul, ← hsm, ← hse]
    refine h1.trans ((congrArg (btA K T ((btPrev T)^[v₀] d) • ·)
      (hgP_c0 (v₀ - 1) (by omega))).trans ?_)
    have hcv : btColor T ((btPrev T)^[v₀] d).fst = false := by rwa [hpv]
    ext q; rw [hAfT _ _ q hcv, Pi.zero_apply]; split_ifs with u1 u2
    · apply Pi.single_eq_of_ne; intro h
      have h0 : q.1 - 1 = v₁ - 1 + (v₀ - 1) := congrArg Fin.val h
      have h1 : q.1 < v₁ - 1 + (v₀ - 1) + 1 := hlenT ▸ q.2; omega
    · rfl
    · rfl
  -- Define `fP : M(btRadP d) →ₗ[Alg] btProj K T j` on basis vectors `p : Fin (v₀ + v₁ - 1)`:
  let pVec : Fin ((btRadP T d).2.length + 1) → btProj K T j := fun p =>
    if p.1 < v₀ - 1 then ⟨btCyc K T (p.1 + 1) ((btPrev T)^[p.1 + 1] d), hc_mem _ d hd_idx⟩
    else if p.1 = v₀ - 1 then socP
    else ⟨btCyc K T (v₀ + v₁ - 1 - p.1) ((btPrev T)^[v₀ + v₁ - 1 - p.1] d.symm),
      hc_mem _ d.symm hds_idx⟩
  let fPK : btStrSpace K (btRadP T d) →ₗ[K] btProj K T j :=
    { toFun := fun x => ∑ p, x p • pVec p
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  -- Darts of `btRadP d`:
  have hdsR : ∀ p : Fin ((btRadP T d).2.length + 1),
      (p.1 ≤ v₀ - 1 → btDarts T (btRadP T d).1 (btRadP T d).2 p.1 = (btPrev T)^[p.1 + 1] d) ∧
      (v₀ - 1 ≤ p.1 → (btDarts T (btRadP T d).1 (btRadP T d).2 p.1).symm =
        (btPrev T)^[v₀ + v₁ - 1 - p.1] d.symm) := fun p => by
    have hp0 : (btPrev T)^[v₀] d = d :=
      (btNextEquiv T).injective.iterate v₀ (by
        change (T.nextDart)^[v₀] _ = (T.nextDart)^[v₀] _
        rw [hnp_it]; exact ((hval.2.2.2 d).1).symm)
    have hp1 : (btPrev T)^[v₁] d.symm = d.symm :=
      (btNextEquiv T).injective.iterate v₁ (by
        change (T.nextDart)^[v₁] _ = (T.nextDart)^[v₁] _
        rw [hnp_it]; exact ((hval.2.2.2 d.symm).1).symm)
    have hL : ∀ k ≤ v₀ - 1, btDarts T (btRadP T d).1 (btRadP T d).2 k = (btPrev T)^[k + 1] d := by
      intro k; induction k with
      | zero => intro _; simp [btRadP, btDarts]
      | succ k ih =>
        intro hk; rw [hd_step _ _ k (by rw [hlenR]; omega)]
        have hfk : (btRadP T d).2[k]'(by rw [hlenR]; omega) = false := hgetR_L _ _ hk
        rw [hfk, ih (by omega), btStep, ← Function.iterate_succ_apply' (btPrev T)]
    have hR : ∀ t ≤ v₁ - 1, (btDarts T (btRadP T d).1 (btRadP T d).2 (v₀ - 1 + t)).symm =
        (btPrev T)^[v₁ - t] d.symm := by
      intro t; induction t with
      | zero =>
        intro _; rw [Nat.add_zero, hL (v₀ - 1) le_rfl, show v₀ - 1 + 1 = v₀ by omega, hp0,
          Nat.sub_zero, hp1]
      | succ t ih =>
        intro ht; rw [show v₀ - 1 + (t + 1) = (v₀ - 1 + t) + 1 by omega,
          hd_step _ _ _ (by rw [hlenR]; omega)]
        have : (btRadP T d).2[v₀ - 1 + t]'(by rw [hlenR]; omega) = true := by
          exact hgetR_R _ _ (by omega)
        rw [this, btStep, SimpleGraph.Dart.symm_symm, ih (by omega),
          show v₁ - t = (v₁ - (t + 1)) + 1 by omega, Function.iterate_succ_apply', btNext_prev]
    refine ⟨hL p.1, fun hge => ?_⟩
    have hp2 : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
    have := hR (p.1 - (v₀ - 1)) (by omega)
    rwa [show v₀ - 1 + (p.1 - (v₀ - 1)) = p.1 by omega,
      show v₁ - (p.1 - (v₀ - 1)) = v₀ + v₁ - 1 - p.1 by omega] at this
  -- Check `B`-linearity of `fPK` on basis vectors `Pi.single p 1`:
  rcases btStrAct_gen K T _ hRad with ⟨hER, hAfR, hAtR, hmkR⟩
  have hA_cyc : ∀ (x y : T.tree.Dart) (k : ℕ), 1 ≤ k →
      btA K T x * btCyc K T k ((btPrev T)^[k] y) =
        if x = (btPrev T)^[k + 1] y then btCyc K T (k + 1) ((btPrev T)^[k + 1] y) else 0 :=
    fun x y k hk => by
      split_ifs with hx
      · rw [hx]; symm; rw [show k + 1 = 1 + k by omega, hadd 1 k, hcyc1, Function.iterate_one,
          show T.nextDart ((btPrev T)^[1 + k] y) = (btPrev T)^[k] y from by
            rw [Nat.add_comm, Function.iterate_succ_apply', btNext_prev]]
      · rw [show k = 1 + (k - 1) by omega, hadd 1 (k - 1), hcyc1, ← mul_assoc,
          hA0 x _ fun he => hx (by
            rw [show 1 + (k - 1) = k by omega] at he
            simpa [Function.iterate_succ_apply', btPrev_next] using congrArg (btPrev T) he.symm),
          zero_mul]
  have hpv0 : (btPrev T)^[v₀] d = d :=
    (btNextEquiv T).injective.iterate v₀ (by
        change (T.nextDart)^[v₀] _ = (T.nextDart)^[v₀] _
        rw [hnp_it]; exact ((hval.2.2.2 d).1).symm)
  have hpv1 : (btPrev T)^[v₁] d.symm = d.symm :=
    (btNextEquiv T).injective.iterate v₁ (by
        change (T.nextDart)^[v₁] _ = (T.nextDart)^[v₁] _
        rw [hnp_it]; exact ((hval.2.2.2 d.symm).1).symm)
  have hfP_lin : (∀ j' v, fPK (btE K T j' • v) = btE K T j' • fPK v) ∧
      (∀ x v, fPK (btA K T x • v) = btA K T x • fPK v) := by
    have hE_p : ∀ j' p, (if btDarts T (btRadP T d).1 (btRadP T d).2 p.1 = btD0s T j'
        then (pVec p).1 else 0) = btE K T j' * (pVec p).1 := fun j' p => by
      have hsrc_c : ∀ (k : ℕ) (y : T.tree.Dart), 1 ≤ k →
          btE K T j' * btCyc K T k y = if j' = btDIdx T y then btCyc K T k y else 0 :=
        fun k y hk => by
          rw [show k = 1 + (k - 1) by omega, hadd 1 (k - 1), hcyc1, ← mul_assoc]
          by_cases hj : j' = btDIdx T y
          · rw [if_pos hj, hj, (btRel_basic K T).2.2.2.1]
          · rw [if_neg hj, (btRel_basic K T).2.2.2.2.2.1 j' y hj, zero_mul]
      have hiff : ∀ z : T.tree.Dart, btColor T z.fst = false →
          (z = btD0s T j' ↔ j' = btDIdx T z) := fun z hz =>
        ⟨fun h => ((btDIdx_spec T (btD0s T j')).2.1 j' ▸ congrArg (btDIdx T) h).symm,
         fun h => h ▸ ((btDIdx_spec T z).2.2.2 hz).symm⟩
      have hiff_p := hiff (btDarts T (btRadP T d).1 (btRadP T d).2 p.1)
        (((btDarts_basic T).1 _ _ _).trans hRad.1)
      have hite : (if btDarts T (btRadP T d).1 (btRadP T d).2 p.1 = btD0s T j'
          then (pVec p).1 else 0) =
          (if j' = btDIdx T (btDarts T (btRadP T d).1 (btRadP T d).2 p.1)
          then (pVec p).1 else 0) := by
        by_cases h0 : j' = btDIdx T (btDarts T (btRadP T d).1 (btRadP T d).2 p.1)
        · rw [if_pos h0, if_pos (hiff_p.mpr h0)]
        · rw [if_neg h0, if_neg (fun h => h0 (hiff_p.mp h))]
      rw [hite]
      dsimp only [pVec]
      by_cases h1 : p.1 < v₀ - 1
      · simp only [h1, ↓reduceIte, hsrc_c _ _ (Nat.succ_pos _), (hdsR p).1 (le_of_lt h1)]
      · by_cases h2 : p.1 = v₀ - 1
        · have hd_p : btDIdx T (btDarts T (btRadP T d).1 (btRadP T d).2 p.1) = j := by
            rw [(hdsR p).1 (le_of_eq h2), h2, show v₀ - 1 + 1 = v₀ by omega, hpv0, hd_idx]
          rw [if_neg h1, if_pos h2, hd_p]; dsimp only [socP]
          by_cases hj : j' = j
          · rw [if_pos hj, hj]
            exact ((btE_mul_bVec K T j (Sum.inr (Sum.inr j))).1 rfl).symm
          · rw [if_neg hj]
            exact ((btE_mul_bVec K T j' (Sum.inr (Sum.inr j))).2 hj).symm
        · have hk1 : 1 ≤ v₀ + v₁ - 1 - p.1 := by
            have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2; omega
          simp only [h1, h2, ↓reduceIte, hsrc_c _ _ hk1]
          rw [← (hdsR p).2 (by omega), (btDIdx_spec T _).1]
    have hA_p : ∀ (x : T.tree.Dart) p,
        fPK (btA K T x • Pi.single p 1) = btA K T x • pVec p := fun x p => by
      apply Subtype.ext
      have hsub_sum : (fPK (btA K T x • (Pi.single p 1 : btStrSpace K (btRadP T d)))).1 =
          ∑ q, ((btA K T x • (Pi.single p 1 : btStrSpace K (btRadP T d))) q) • (pVec q).1 :=
        AddSubmonoidClass.coe_finsetSum _ _
      exact hsub_sum.trans (by
      cases hc : btColor T x.fst
      · have hne_sym : ∀ k, x ≠ (btPrev T)^[k] d.symm := fun k he => by
          have : btColor T ((btPrev T)^[k] d.symm).fst = true := by
            have hf : ((btPrev T)^[k] d.symm).fst = d.symm.fst := by
              clear he; induction k with
              | zero => rfl
              | succ k ih => rw [Function.iterate_succ_apply']; exact ih
            exact hf.symm ▸ hds_col
          rw [← he, hc] at this; cases this
        by_cases h1 : p.1 < v₀ - 1
        · let q₁ : Fin ((btRadP T d).2.length + 1) := ⟨p.1 + 1, by simp only [hlenR]; omega⟩
          rw [Finset.sum_eq_single q₁ (fun q _ hq => by
            rw [hAfR x _ q hc]; split_ifs with u1 u2
            · rw [Pi.single_eq_of_ne fun he => hq (Fin.ext (by
                have := congrArg Fin.val he; dsimp [q₁] at this ⊢; omega)), zero_smul]
            · exact zero_smul _ _
            · exact zero_smul _ _) (by simp)]
          have hb : (btRadP T d).2[p.1]'(by simp only [hlenR]; omega) = false := by
            exact hgetR_L _ _ (by omega)
          rw [hAfR x _ q₁ hc, dif_pos (Nat.succ_pos p.1)]; dsimp only [q₁, Nat.add_sub_cancel]
          simp only [
            ite_smul, zero_smul]
          change (if _ then _ else _) = btA K T x * (pVec p).1
          dsimp only [pVec, q₁]; rw [if_pos h1, hA_cyc x d (p.1 + 1) (Nat.succ_pos _)]
          have hps : (Pi.single p (1 : K) : btStrSpace K (btRadP T d)) ⟨p.1 + 1 - 1, _⟩ = 1 :=
            Pi.single_eq_same p 1
          have hit2 : (btPrev T)^[p.1 + 1 + 1] d = (btPrev T)^[p.1] (btPrev T (btPrev T d)) := by
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          by_cases h1' : p.1 + 1 < v₀ - 1
          · by_cases hx : x = (btPrev T)^[p.1 + 1 + 1] d
            · have hc1 : (btRadP T d).2[p.1 + 1 - 1]'(by omega) = false ∧
                  x = btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 + 1) :=
                ⟨hb, hx.trans ((hdsR q₁).1 (by dsimp [q₁]; omega)).symm⟩
              rw [if_pos hc1, if_pos hx, if_pos h1', hps, one_smul]
            · have hc1 : ¬ ((btRadP T d).2[p.1 + 1 - 1]'(by omega) = false ∧
                  x = btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 + 1)) := fun g =>
                hx (g.2.trans ((hdsR q₁).1 (by dsimp [q₁]; omega)))
              rw [if_neg hc1, if_neg hx]
          · have he : p.1 + 1 = v₀ - 1 := by omega
            have hsc : btCyc K T (p.1 + 1 + 1) ((btPrev T)^[p.1 + 1 + 1] d) = btSoc K T j := by
              rw [show p.1 + 1 + 1 = v₀ by omega, hpv0]
              exact (hcsoc d).trans (congrArg (btSoc K T) hd_idx)
            by_cases hx : x = (btPrev T)^[p.1 + 1 + 1] d
            · have hc1 : (btRadP T d).2[p.1 + 1 - 1]'(by omega) = false ∧
                  x = btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 + 1) :=
                ⟨hb, hx.trans ((hdsR q₁).1 (by dsimp [q₁]; omega)).symm⟩
              rw [if_pos hc1, if_pos hx, if_neg h1', if_pos he, hps, one_smul]; exact hsc.symm
            · have hc1 : ¬ ((btRadP T d).2[p.1 + 1 - 1]'(by omega) = false ∧
                  x = btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 + 1)) := fun g =>
                hx (g.2.trans ((hdsR q₁).1 (by dsimp [q₁]; omega)))
              rw [if_neg hc1, if_neg hx]
        · rw [Finset.sum_eq_zero (fun q _ => by
            rw [hAfR x _ q hc]; split_ifs with u1 u2
            · by_cases hqp : q.1 - 1 = p.1
              · have ht : (btRadP T d).2[q.1 - 1]'(by have := q.2; omega) = true :=
                  hgetR_R _ _ (by omega)
                exact absurd (u2.1.symm.trans ht) Bool.false_ne_true
              · rw [Pi.single_eq_of_ne (fun he => hqp (congrArg Fin.val he)), zero_smul]
            · exact zero_smul _ _
            · exact zero_smul _ _)]
          change (0 : Alg) = btA K T x * (pVec p).1
          dsimp only [pVec]; rw [if_neg h1]; split_ifs with h2
          · exact ((hAsoc j x).1).symm
          · have hk1 : 1 ≤ v₀ + v₁ - 1 - p.1 := by
              have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2; omega
            rw [hA_cyc x d.symm _ hk1, if_neg (hne_sym _)]
      · have hne_d : ∀ k, x ≠ (btPrev T)^[k] d := fun k he => by
          have hf : ((btPrev T)^[k] d).fst = d.fst := by
            clear he; induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply']; exact ih
          have := hf ▸ hd_col; rw [← he, hc] at this; cases this
        by_cases hgt : v₀ - 1 < p.1
        · let q₁ : Fin ((btRadP T d).2.length + 1) := ⟨p.1 - 1, by omega⟩
          rw [Finset.sum_eq_single q₁ (fun q _ hq => by
            rw [hAtR x _ q hc]; split_ifs with u1 u2
            · rw [Pi.single_eq_of_ne fun he => hq (Fin.ext (by
                have := congrArg Fin.val he; dsimp [q₁] at this ⊢; omega)), zero_smul]
            · exact zero_smul _ _
            · exact zero_smul _ _) (by simp)]
          have hp2' : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
          have hq1_lt : p.1 - 1 < (btRadP T d).2.length := by
            simp only [btRadP, List.length_append, List.length_replicate]
            change p.1 - 1 < v₀ - 1 + (v₁ - 1); omega
          have hb : (btRadP T d).2[p.1 - 1]'hq1_lt = true := hgetR_R _ _ (by omega)
          rw [hAtR x _ q₁ hc, dif_pos (show q₁.1 < (btRadP T d).2.length from hq1_lt)]
          dsimp only [q₁]
          simp only [show p.1 - 1 + 1 = p.1 by omega,
            ite_smul, zero_smul]
          have hp2' : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
          have hk1 : 1 ≤ v₀ + v₁ - 1 - p.1 := by omega
          change (if _ then _ else _) = btA K T x * (pVec p).1
          dsimp only [pVec, q₁]
          rw [if_neg (show ¬ p.1 < v₀ - 1 by omega), if_neg (show p.1 ≠ v₀ - 1 by omega),
            hA_cyc x d.symm _ hk1, show v₀ + v₁ - 1 - p.1 + 1 = v₀ + v₁ - 1 - (p.1 - 1) by omega]
          have hps' : (Pi.single p (1 : K) : btStrSpace K (btRadP T d)) ⟨p.1, p.2⟩ = 1 :=
            Pi.single_eq_same p 1
          have hnl : ¬ p.1 - 1 < v₀ - 1 := by omega
          by_cases he : p.1 - 1 = v₀ - 1
          · have hsc : btCyc K T (v₀ + v₁ - 1 - (p.1 - 1))
                ((btPrev T)^[v₀ + v₁ - 1 - (p.1 - 1)] d.symm) = btSoc K T j := by
              rw [show v₀ + v₁ - 1 - (p.1 - 1) = v₁ by omega, hpv1]
              exact (hcsoc d.symm).trans (congrArg (btSoc K T) hds_idx)
            have hds_q : (btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 - 1)).symm =
                (btPrev T)^[v₀ + v₁ - 1 - (p.1 - 1)] d.symm :=
              (hdsR q₁).2 (by dsimp [q₁]; omega)
            by_cases hx : x = (btPrev T)^[v₀ + v₁ - 1 - (p.1 - 1)] d.symm
            · rw [if_pos ⟨hb, hx.trans hds_q.symm⟩, if_pos hx, if_neg hnl, if_pos he,
                hps', one_smul]; exact hsc.symm
            · rw [if_neg fun g => hx (g.2.trans hds_q), if_neg hx]
          · have hds_q : (btDarts T (btRadP T d).1 (btRadP T d).2 (p.1 - 1)).symm =
                (btPrev T)^[v₀ + v₁ - 1 - (p.1 - 1)] d.symm :=
              (hdsR q₁).2 (by dsimp [q₁]; omega)
            by_cases hx : x = (btPrev T)^[v₀ + v₁ - 1 - (p.1 - 1)] d.symm
            · rw [if_pos ⟨hb, hx.trans hds_q.symm⟩, if_pos hx, if_neg hnl, if_neg he,
                hps', one_smul]
            · rw [if_neg fun g => hx (g.2.trans hds_q), if_neg hx]
        · rw [Finset.sum_eq_zero (fun q _ => by
            rw [hAtR x _ q hc]; split_ifs with u1 u2
            · by_cases hqp : q.1 + 1 = p.1
              · have : (btRadP T d).2[q.1]'u1 = false := by
                  exact hgetR_L _ _ (by omega)
                exact absurd (u2.1.symm.trans this) Bool.false_ne_true.symm
              · rw [Pi.single_eq_of_ne (fun he => hqp (congrArg Fin.val he)), zero_smul]
            · exact zero_smul _ _
            · exact zero_smul _ _)]
          change (0 : Alg) = btA K T x * (pVec p).1
          dsimp only [pVec]; split_ifs with h1 h2
          · rw [hA_cyc x d _ (Nat.succ_pos _), if_neg (hne_d _)]
          · exact ((hAsoc j x).1).symm
          · omega)
    refine ⟨fun j' v => Subtype.ext ?_, fun x v => ?_⟩
    · have hs1 : (fPK (btE K T j' • v)).1 = ∑ p, ((btE K T j' • v) p) • (pVec p).1 :=
        AddSubmonoidClass.coe_finsetSum _ _
      have hs2 : (fPK v).1 = ∑ p, v p • (pVec p).1 := AddSubmonoidClass.coe_finsetSum _ _
      change (fPK (btE K T j' • v)).1 = btE K T j' * (fPK v).1
      rw [hs1, hs2, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hER, mul_smul_comm, ← hE_p j' p]; split_ifs <;> simp
    · have hv : v = ∑ p, v p • Pi.single p (1 : K) := by ext p; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_comm (btA K T x) (v p) (Pi.single p 1 : btStrSpace K (btRadP T d)),
        fPK.map_smul, fPK.map_smul, hA_p, smul_comm (v p) (btA K T x) (pVec p)]
      congr 2; dsimp only [fPK]; simp [Pi.single_apply]
  rcases hmkR fPK hfP_lin with ⟨fP, hfP⟩
  -- Check `gP (fP x)`, injectivity of `fP`, surjectivity of `gP`, exactness, and `ker gP`.
  have hgf : ∀ (x : btStrSpace K (btRadP T d)) (q : Fin ((btTopP T d).2.length + 1)),
      gP (fP x) q =
        if h0 : v₁ ≤ q.1 then x ⟨q.1 - v₁, by
          have hq2 : q.1 < v₁ - 1 + (v₀ - 1) + 1 := hlenT ▸ q.2; rw [hlenR]; omega⟩
        else if h1 : q.1 + 1 < v₁ then x ⟨v₀ + q.1, by rw [hlenR]; omega⟩
        else 0 := fun x q => by
    have hg_p : ∀ p, gP (pVec p) =
        if h1 : p.1 < v₀ - 1 then Pi.single ⟨v₁ + p.1, by rw [hlenT]; omega⟩ 1
        else if h2 : p.1 = v₀ - 1 then 0
        else Pi.single ⟨v₁ - 1 - (v₀ + v₁ - 1 - p.1), by
          have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2; rw [hlenT]; omega⟩ 1 := fun p => by
      dsimp only [pVec]; split_ifs with h1 h2
      · refine (hgP_c0 (p.1 + 1) (by omega)).trans (congrArg (fun r => Pi.single r 1)
          (Fin.ext (by dsimp only; omega)))
      · exact hgP_soc
      · have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2; exact hgP_c1 _ (by omega)
    rw [hfP]; dsimp only [fPK, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hg_p]
    have : q.1 < v₁ - 1 + (v₀ - 1) + 1 := hlenT ▸ q.2
    by_cases h0 : v₁ ≤ q.1
    · rw [dif_pos h0, Finset.sum_eq_single ⟨q.1 - v₁, by rw [hlenR]; omega⟩
        (fun p _ hp => by
          split_ifs with u1 u2
          · rw [Pi.single_eq_of_ne fun he => hp (Fin.ext (by
              have := congrArg Fin.val he; dsimp at this ⊢; omega)), mul_zero]
          · simp
          · rw [Pi.single_eq_of_ne fun he => by
              have h0 := congrArg Fin.val he; dsimp only at h0; omega, mul_zero]) (by simp)]
      rw [dif_pos (by dsimp; omega),
        show (⟨v₁ + (q.1 - v₁), _⟩ : Fin _) = q from Fin.ext (by dsimp only; omega),
        Pi.single_eq_same, mul_one]
    · rw [dif_neg h0]
      by_cases h1 : q.1 + 1 < v₁
      · rw [dif_pos h1, Finset.sum_eq_single ⟨v₀ + q.1, by rw [hlenR]; omega⟩
          (fun p _ hp => by
            split_ifs with u1 u2
            · rw [Pi.single_eq_of_ne fun he => by
                have h0 := congrArg Fin.val he; dsimp only at h0; omega, mul_zero]
            · simp
            · rw [Pi.single_eq_of_ne (fun he => hp (Fin.ext (by
                have hve := congrArg Fin.val he
                have hp2 : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
                dsimp only at hve ⊢; omega))), mul_zero])
            (fun hn => absurd (Finset.mem_univ _) hn)]
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega),
          show (⟨v₁ - 1 - (v₀ + v₁ - 1 - (v₀ + q.1)), _⟩ : Fin _) = q from
            Fin.ext (by dsimp; omega), Pi.single_eq_same, mul_one]
      · rw [dif_neg h1]; refine Finset.sum_eq_zero fun p _ => ?_
        have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
        split_ifs with u1 u2
        · rw [Pi.single_eq_of_ne (fun he => by
            have h0 := congrArg Fin.val he; change q.1 = v₁ + p.1 at h0; omega), mul_zero]
        · simp
        · rw [Pi.single_eq_of_ne (fun he => by
            have h0 := congrArg Fin.val he
            change q.1 = v₁ - 1 - (v₀ + v₁ - 1 - p.1) at h0; omega), mul_zero]
  have hfP_inj : Function.Injective fP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    change fP x = 0 at hx
    have hgx := fun q => congrFun (congrArg gP hx) q
    have hno_mid : ∀ p : Fin ((btRadP T d).2.length + 1), p.1 ≠ v₀ - 1 → x p = 0 := fun p hp => by
      have : p.1 < v₀ - 1 + (v₁ - 1) + 1 := hlenR ▸ p.2
      by_cases h1 : p.1 < v₀ - 1
      · have h0 := hgx ⟨v₁ + p.1, by rw [hlenT]; omega⟩
        rw [hgf, dif_pos (by dsimp; omega), map_zero, Pi.zero_apply] at h0
        simpa [show (⟨v₁ + p.1 - v₁, _⟩ : Fin _) = p from Fin.ext (by dsimp; omega)] using h0
      · have h0 := hgx ⟨p.1 - v₀, by rw [hlenT]; omega⟩
        rw [hgf, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega), map_zero, Pi.zero_apply]
          at h0
        simpa [show (⟨v₀ + (p.1 - v₀), _⟩ : Fin _) = p from Fin.ext (by dsimp; omega)] using h0
    let pM : Fin ((btRadP T d).2.length + 1) := ⟨v₀ - 1, by rw [hlenR]; omega⟩
    have honly : fP x = x pM • socP := by
      rw [hfP]; dsimp [fPK]
      rw [Finset.sum_eq_single pM (fun p _ hp => by
        rw [hno_mid p (fun h => hp (Fin.ext h)), zero_smul]) (by simp)]
      dsimp [pVec, pM]; rw [if_neg (lt_irrefl _), if_pos rfl]
    rw [honly] at hx
    have hxm : x pM = 0 := by
      have := congrArg (fun z => (btBasis K T).repr z (Sum.inr (Sum.inr j)))
        (congrArg Subtype.val hx)
      have h0 : (btBasis K T).repr (x pM • btSoc K T j) (Sum.inr (Sum.inr j)) =
        (btBasis K T).repr 0 (Sum.inr (Sum.inr j)) := this
      replace this := h0
      rwa [map_smul, show btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) from
        (btBasis_apply K T (Sum.inr (Sum.inr j))).symm, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at this
    ext p; by_cases hp : p = pM
    · rw [hp]; exact hxm
    · exact hno_mid p fun h => hp (Fin.ext h)
  have hgP_surj : ∀ q : Fin ((btTopP T d).2.length + 1), ∃ y, gP y = Pi.single q 1 := fun q => by
    have : q.1 < v₁ - 1 + (v₀ - 1) + 1 := hlenT ▸ q.2
    by_cases h0 : v₁ - 1 ≤ q.1
    · refine ⟨⟨btCyc K T (q.1 - (v₁ - 1)) ((btPrev T)^[q.1 - (v₁ - 1)] d), hc_mem _ d hd_idx⟩, ?_⟩
      exact (hgP_c0 (q.1 - (v₁ - 1)) (by omega)).trans (congrArg (fun r => Pi.single r 1)
        (Fin.ext (by dsimp only; omega)))
    · refine ⟨⟨btCyc K T (v₁ - 1 - q.1) ((btPrev T)^[v₁ - 1 - q.1] d.symm),
        hc_mem _ d.symm hds_idx⟩, ?_⟩
      exact (hgP_c1 (v₁ - 1 - q.1) (by omega)).trans (congrArg (fun r => Pi.single r 1)
        (Fin.ext (by dsimp only; omega)))
  -- Dimension count gives `ker(ev_{qTop} ∘ gP) = range(fP)` and `ker(gP) = K · socP` in 5 lines.
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  let _ : FiniteDimensional K Alg := Module.Finite.of_basis (btBasis K T)
  let _ : FiniteDimensional K (btProj K T j) :=
    FiniteDimensional.of_injective
      { toFun := fun y : btProj K T j => y.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      Subtype.val_injective
  have hP_dim : Module.finrank K (btProj K T j) = v₀ + v₁ := (btProj_spec K T).1 j
  let fPK' : btStrSpace K (btRadP T d) →ₗ[K] btProj K T j := fP.restrictScalars K
  let gPK' : btProj K T j →ₗ[K] btStrSpace K (btTopP T d) := gP.restrictScalars K
  let evTop : btProj K T j →ₗ[K] K := (LinearMap.proj qTop).comp gPK'
  have hrfP : LinearMap.range fPK' = LinearMap.ker evTop := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩; change gP (fP x) qTop = 0
      rw [hgf]; dsimp [qTop]; rw [dif_neg (by omega), dif_neg (by omega)]
    · have h1 : Module.finrank K (LinearMap.range fPK') = v₀ + v₁ - 1 := by
        have hdom : Module.finrank K (Fin ((btRadP T d).2.length + 1) → K) = v₀ + v₁ - 1 := by
          rw [Module.finrank_pi, Fintype.card_fin, hlenR]; omega
        exact (LinearMap.finrank_range_of_inj (f := fPK') hfP_inj).trans hdom
      have h2 := LinearMap.finrank_range_add_finrank_ker evTop
      have h3 : Module.finrank K (LinearMap.range evTop) = 1 := by
        have ht : LinearMap.range evTop = ⊤ := LinearMap.range_eq_top.mpr fun c =>
          ⟨c • eP, by change (gP (c • eP)) qTop = c; simp [LinearMap.map_smul_of_tower, hgP_e]⟩
        rw [ht, finrank_top, Module.finrank_self]
      omega
  have hkgP : LinearMap.ker gPK' = Submodule.span K {socP} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ rfl; exact hgP_soc
    · have h1 := LinearMap.finrank_range_add_finrank_ker gPK'
      have ht : LinearMap.range gPK' = ⊤ := LinearMap.range_eq_top.mpr fun w => by
        choose y hy using hgP_surj
        exact ⟨∑ q, w q • y q, by
          change gP _ = w; simp only [map_sum, LinearMap.map_smul_of_tower, hy]
          ext q; simp [Pi.single_apply]⟩
      have h1' : v₁ - 1 + (v₀ - 1) + 1 + Module.finrank K (LinearMap.ker gPK') = v₀ + v₁ := by
        rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin, hP_dim] at h1
        omega
      have hsoc_ne : socP ≠ 0 := fun h0 => one_ne_zero (α := K) (by
        have h1 := congrArg (fun z => (btBasis K T).repr z (Sum.inr (Sum.inr j)))
          (show btSoc K T j = 0 from congrArg Subtype.val h0)
        rw [show btSoc K T j = btBasis K T (Sum.inr (Sum.inr j)) from
          (btBasis_apply K T (Sum.inr (Sum.inr j))).symm,
          Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at h1
        exact h1)
      rw [finrank_span_singleton hsoc_ne]; omega
  exact ⟨fP, gP, hfP_inj, hgf, hgP_surj,
    fun y hy => by
      have hm : y ∈ LinearMap.range fPK' := hrfP.symm ▸ (hy : y ∈ LinearMap.ker evTop)
      rcases LinearMap.mem_range.mp hm with ⟨x, hx⟩; exact ⟨x, hx⟩,
    fun y hy => by
      have hm : y ∈ K ∙ socP := hkgP ▸ (hy : y ∈ LinearMap.ker gPK')
      rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩; exact ⟨c, hc.symm⟩⟩

/-! ### 7D.4. Radical factorization, Heller syzygy, and `brauerSplitStableTube` -/

/-- Closed-form Krause radical factorization: every non-unit `ψ ∈ End_B(M(s))` on a valid string
`s` splits as `αR ∘ btFR + αL ∘ btFL` (with zero projective term even when `s = btRadP d_j`). -/
private lemma btValid_leftDown (T : BrauerTree) {s sL : BTStr T}
    (hs : btValid T s) (hL : btLeftDown T s = some sL) : btValid T sL := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  let n := s.2.length; let ds := btDarts T s.1 s.2
  let kf := btLeadRun false s.2
  rcases btLeadRun_spec false s.2 with ⟨hkf_le, hkf_all, hkf_nx, _⟩
  dsimp only [btLeftDown] at hL; split_ifs at hL with hmx hkn
  · injection hL with e; subst e
    have hc : ∀ k ≤ n, btColor T (ds k).fst = false := by
      intro k; induction k with
      | zero => intro _; simpa [ds, btDarts] using hs.1
      | succ k ih =>
        intro hk; dsimp only [ds]
        rw [hd_step s.1 s.2 k (by omega), (btStep_spec T _ _).2.2.1]; exact ih (by omega)
    refine ⟨hc (kf + 1) (by omega), fun p r b hr hpr hall => ?_⟩
    have hd' : btDarts T (btDarts T s.1 s.2 (btLeadRun false s.2 + 1))
        (s.2.drop (btLeadRun false s.2 + 1)) p = ds (kf + 1 + p) := by
      have h0 := hd_ap2 s.1 (s.2.take (kf + 1)) (s.2.drop (kf + 1)) p
      have hlt : (s.2.take (kf + 1)).length = kf + 1 := List.length_take_of_le (by omega)
      have h1 := hd_ap1 s.1 (s.2.take (kf + 1)) (s.2.drop (kf + 1)) (kf + 1) (by omega)
      rw [List.take_append_drop] at h0 h1
      rw [hlt, ← h1] at h0; exact h0.symm
    rw [List.length_drop] at hpr
    have hb0 := hs.2 (kf + 1 + p) r b hr (by change _ ≤ n; omega)
      fun t ht => by simpa [kf, List.getElem_drop, add_assoc] using hall t ht
    simpa only [btRunVert, hd'] using hb0
  · injection hL with e; subst e
    set dp := btStepInv T s.1 false; set v₁ := T.valency dp.snd
    have hv₁ : 1 ≤ v₁ := (hval.2.1 dp.snd).2.2
    have hcol : ∀ r (x : T.tree.Dart), btColor T x.fst = false →
        btColor T ((fun y => btStepInv T y true)^[r] x).fst = false := by
      intro r; induction r with
      | zero => intro _ h; exact h
      | succ r ih =>
        intro x h; rw [Function.iterate_succ_apply', (btStep_spec T _ true).2.2.2]; exact ih x h
    have hc0 : btColor T ((fun y => btStepInv T y true)^[v₁ - 1] dp).fst = false :=
      hcol _ dp ((btStep_spec T s.1 false).2.2.2.trans hs.1)
    set dL₀ := (fun y => btStepInv T y true)^[v₁ - 1] dp
    set bsL := List.replicate (v₁ - 1) true ++ false :: s.2
    have hcan : ∀ r (x : T.tree.Dart),
        (fun y => btStep T y true)^[r] ((fun y => btStepInv T y true)^[r] x) = x := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          ih, (btStep_spec T x true).2.1]
    have hdm : btDarts T dL₀ bsL (v₁ - 1) = dp := by
      rw [hd_ap1 dL₀ (List.replicate (v₁ - 1) true) _ (v₁ - 1) (by simp), hd_rep]
      exact hcan (v₁ - 1) dp
    have hbm_lt : v₁ - 1 < bsL.length := by
      simp only [bsL, List.length_append, List.length_replicate, List.length_cons]; omega
    have hbm0 : bsL[v₁ - 1]'hbm_lt = false := by
      simp [bsL, List.getElem_append_right]
    have hdv : btDarts T dL₀ bsL v₁ = s.1 := by
      rw [show v₁ = (v₁ - 1) + 1 by omega, hd_step dL₀ bsL (v₁ - 1) hbm_lt,
        hdm, hbm0]; exact (btStep_spec T s.1 false).2.1
    have hdhi : ∀ k ≤ n, btDarts T dL₀ bsL (v₁ + k) = ds k := by
      intro k; induction k with
      | zero => intro _; simpa [ds, btDarts] using hdv
      | succ k ih =>
        intro hk; dsimp only [ds]
        have hvk : v₁ + k < bsL.length := by
          have : bsL.length = v₁ + n := by simp [bsL, n]; omega
          omega
        have hbg : bsL[v₁ + k]'hvk = s.2[k]'(by omega) := by
          dsimp only [bsL]; rw [List.getElem_append_right (by simp; omega)]
          simp [show v₁ + k - (v₁ - 1) = k + 1 by omega]
        rw [show v₁ + (k + 1) = (v₁ + k) + 1 by omega,
          hd_step dL₀ bsL (v₁ + k) hvk, ih (by omega), hbg, hd_step s.1 s.2 k (by omega)]
    refine ⟨hc0, fun p r b hr hpr hall => ?_⟩
    have hbl : bsL.length = v₁ + n := by simp [bsL, n]; omega
    rw [hbl] at hpr
    by_cases hp1 : p < v₁ - 1
    · have hb : b = true := by
        have h0 := hall 0 hr; simp only [add_zero] at h0; rw [← h0]
        dsimp only [bsL]; rw [List.getElem_append_left (by simp; omega)]; simp
      subst hb
      have hle : p + r ≤ v₁ - 1 := Classical.byContradiction fun hg =>
        Bool.false_ne_true (hbm0.symm.trans
          ((getElem_congr_idx (by omega)).trans (hall (v₁ - 1 - p) (by omega))))
      have hsnd : ∀ k ≤ v₁ - 1, (btDarts T dL₀ bsL (v₁ - 1 - k)).snd = dp.snd := by
        intro k; induction k with
        | zero => intro _; simp [hdm]
        | succ k ih =>
          intro hk; have hs0 := hd_step dL₀ bsL (v₁ - 1 - (k + 1)) (by rw [hbl]; omega)
          have hbt' : bsL[v₁ - 1 - (k + 1)]'(by rw [hbl]; omega) = true := by
            dsimp only [bsL]; rw [List.getElem_append_left (by simp; omega)]; simp
          rw [show v₁ - 1 - (k + 1) + 1 = v₁ - 1 - k by omega, hbt'] at hs0
          exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
      have hp_snd := hsnd (v₁ - 1 - p) (by omega)
      rw [show v₁ - 1 - (v₁ - 1 - p) = p by omega] at hp_snd
      simp only [btRunVert, ↓reduceIte, hp_snd]; change r < v₁; omega
    · by_cases hp2 : p = v₁ - 1
      · subst hp2
        have hb : b = false := (hall 0 hr).symm.trans hbm0; subst hb
        have hle : r - 1 ≤ kf := Classical.byContradiction fun hg => by
          have ht : s.2[kf]'(by omega) = true := hkf_nx (by omega)
          have hf := hall (kf + 1) (by omega)
          dsimp only [bsL] at hf
          rw [List.getElem_append_right (by rw [List.length_replicate]; omega)] at hf
          simp only [List.length_replicate,
            show v₁ - 1 + (kf + 1) - (v₁ - 1) = kf + 1 by omega, List.getElem_cons_succ] at hf
          exact Bool.false_ne_true (hf.symm.trans ht)
        have hkf_lt : kf + 1 < T.valency s.1.fst := lt_of_le_of_ne
          (by rcases Nat.eq_zero_or_pos kf with h0 | hpos
              · have := (hval.2.1 s.1.fst).2.2; omega
              · have hb0 := hs.2 0 kf false hpos (by simpa only [zero_add] using hkf_le)
                  fun t ht => (getElem_congr_idx (Nat.zero_add t)).trans (hkf_all t ht)
                have hd0 : btDarts T s.1 s.2 0 = s.1 := by cases s.2 <;> rfl
                dsimp only [btRunVert] at hb0
                rw [if_neg Bool.false_ne_true, hd0] at hb0; omega) hmx
        have hdpf : dp.fst = s.1.fst := rfl
        dsimp only [btRunVert]; rw [if_neg Bool.false_ne_true, hdm, hdpf]; omega
      · have hb0 := hs.2 (p - v₁) r b hr (by omega) fun t ht => by
          have hf := hall t ht; dsimp only [bsL] at hf
          rw [List.getElem_append_right (by simp; omega)] at hf
          simp only [List.length_replicate,
            show p + t - (v₁ - 1) = (p - v₁ + t) + 1 by omega, List.getElem_cons_succ] at hf
          exact hf
        have hdp : btDarts T dL₀ bsL p = ds (p - v₁) :=
          (congrArg (btDarts T dL₀ bsL) (show p = v₁ + (p - v₁) by omega)).trans
            (hdhi (p - v₁) (by omega))
        simpa only [btRunVert, hdp] using hb0

lemma btStr_rad_fac (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) :
    let _ := btStrModInst K T s hs
    ∀ ψ : Module.End (BrauerTreeAlgebra K T) (btStrSpace K s), ¬ IsUnit ψ →
      ∃ (αR : ∀ (sR : BTStr T) (hsR : btValid T sR), btRightUp T s = some sR →
          let _ := btStrModInst K T sR hsR
          btStrSpace K sR →ₗ[BrauerTreeAlgebra K T] btStrSpace K s)
        (αL : ∀ (sL : BTStr T) (hsL : btValid T sL), btLeftDown T s = some sL →
          let _ := btStrModInst K T sL hsL
          btStrSpace K sL →ₗ[BrauerTreeAlgebra K T] btStrSpace K s),
        ∀ x : btStrSpace K s,
          (match hR : btRightUp T s with
            | none => 0
            | some sR => αR sR (btValid_rightUp T hs hR) hR
                (btFR K T hs (btValid_rightUp T hs hR) hR x)) +
          (match hL : btLeftDown T s with
            | none => 0
            | some sL =>
                @dite _ (btValid T sL) (Classical.propDecidable _)
                  (fun hsL => αL sL hsL hL (btFL K T hs hsL hL x)) (fun _ => 0)) = ψ x := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
  have hval := btValency_spec T
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  rcases btLeftLe_order with ⟨_, hL_anti, _, _⟩
  rcases btStrAct_gen K T s hs with ⟨hE, hAf, hAt, _⟩
  let n := s.2.length; let ds := btDarts T s.1 s.2
  intro _ ψ hnu
  let M : Fin (n + 1) → Fin (n + 1) → K := fun p q => ψ (Pi.single p 1) q
  rcases btStrHom_laws K T hs hs ψ with ⟨hdart, hf1, ht1, hf2, ht2, hord⟩
  have hdiag0 : ∀ p, M p p = 0 := by
    have heq : ∀ k (hk : k ≤ n), M ⟨k, by omega⟩ ⟨k, by omega⟩ = M 0 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; refine (?_ : M ⟨k + 1, _⟩ ⟨k + 1, _⟩ = M ⟨k, _⟩ ⟨k, _⟩).trans (ih (by omega))
        cases hb : s.2[k]'(by omega)
        · have h0 := hf1 ⟨k, by omega⟩ (by dsimp only; omega) ⟨k + 1, by omega⟩ hb
          rw [dif_pos ⟨Nat.succ_pos k, Nat.succ_pos k, by simpa using hb, rfl⟩] at h0
          exact h0
        · have h0 := ht1 ⟨k + 1, by omega⟩ (Nat.succ_pos k) ⟨k, by omega⟩
            (by simpa only [Nat.add_sub_cancel] using hb)
          rw [dif_pos ⟨by dsimp only; omega, by dsimp only; omega, hb, rfl⟩] at h0
          exact h0.symm
    have h00 : M 0 0 = 0 := by
      by_contra hc
      rcases ((btStr_splitLocal_noniso K T).1 s hs).2 with ⟨N, hNid, hNnil, hNsp⟩
      rcases hNsp ψ with ⟨c, hψc⟩
      have hne : c ≠ 0 := by
        intro hc0; simp only [hc0, map_zero, sub_zero] at hψc
        rcases hNnil ψ hψc with ⟨m, hm⟩
        have hpow : ∀ k, (ψ ^ k) (Pi.single 0 1) 0 = M 0 0 ^ k := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, pow_succ']
            have hv : (ψ ^ k) (Pi.single 0 1) =
                ∑ r, ((ψ ^ k) (Pi.single 0 1) r) • Pi.single r (1 : K) := by
              ext r; simp [Pi.single_apply]
            rw [hv]; simp only [map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single 0 (fun r _ hr => by
              by_cases h1 : (ψ ^ k) (Pi.single 0 1) r = 0
              · simp [h1]
              · by_cases h2 : M r 0 = 0
                · exact mul_eq_zero_of_right _ h2
                · have o1 := (btStrHom_laws K T hs hs (ψ ^ k)).2.2.2.2.2 0 r h1
                  have o2 := (hord r 0 h2).1
                  have hre := congrArg List.length (hL_anti o2 o1.1)
                  have hr0 : r.1 = 0 := by
                    simp only [btLArm, List.length_reverse, List.length_take, Fin.val_zero] at hre
                    have := r.2; omega
                  exact absurd (Fin.ext hr0) hr) (by simp)]
            rw [ih, mul_comm]
        have := hpow m; rw [hm] at this; exact pow_ne_zero m hc this.symm
      refine hnu ?_
      rw [show ψ = algebraMap K _ c * (1 - -(algebraMap K _ c⁻¹ * (ψ - algebraMap K _ c))) by
        rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne,
          map_one, one_mul, add_sub_cancel]]
      rcases hNnil _ (hNid _ hψc _).2 with ⟨m, hm⟩
      exact IsUnit.mul ⟨⟨algebraMap K _ c, algebraMap K _ c⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hne, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hne, map_one]⟩, rfl⟩
        (isUnit_one_sub_of_nilp ⟨m, by rw [neg_pow, hm, mul_zero]⟩)
    exact fun p => (heq p.1 (by omega)).trans h00
  have hneq : ∀ p q, M p q ≠ 0 → p ≠ q := fun p q h he => h (he ▸ hdiag0 p)
  have mkMat : ∀ (s₁ : BTStr T) (h₁ : btValid T s₁)
      (A : Fin (s₁.2.length + 1) → Fin (n + 1) → K),
      (∀ p q, A p q ≠ 0 → btDarts T s₁.1 s₁.2 p.1 = ds q.1) →
      (∀ p q,
        (∀ hp : p.1 < s₁.2.length, s₁.2[p.1]'hp = false →
          A ⟨p.1 + 1, by omega⟩ q =
            if hq : 0 < q.1 then
              if s.2[q.1 - 1]'(by omega) = false ∧ btDarts T s₁.1 s₁.2 (p.1 + 1) = ds q.1 then
                A p ⟨q.1 - 1, by omega⟩ else 0 else 0) ∧
        (∀ hq : 0 < q.1, s.2[q.1 - 1]'(by omega) = false → A p ⟨q.1 - 1, by omega⟩ ≠ 0 →
          ∃ hp : p.1 < s₁.2.length, s₁.2[p.1]'hp = false ∧
            ds q.1 = btDarts T s₁.1 s₁.2 (p.1 + 1))) →
      (∀ p q,
        (∀ hp : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true →
          A ⟨p.1 - 1, by omega⟩ q =
            if hq : q.1 < n then
              if s.2[q.1]'hq = true ∧ btDarts T s₁.1 s₁.2 (p.1 - 1) = ds q.1 then
                A p ⟨q.1 + 1, by omega⟩ else 0 else 0) ∧
        (∀ hq : q.1 < n, s.2[q.1]'hq = true → A p ⟨q.1 + 1, by omega⟩ ≠ 0 →
          ∃ hp : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true ∧
            ds q.1 = btDarts T s₁.1 s₁.2 (p.1 - 1))) →
      let _ := btStrModInst K T s₁ h₁
      ∃ g : btStrSpace K s₁ →ₗ[Alg] btStrSpace K s, ∀ v q, g v q = ∑ p, v p * A p q :=
    fun s₁ h₁ A hAd hAf_l hAt_l => by
      let _ := btStrModInst K T s₁ h₁; let _ := btStrMod_tower K T s₁ h₁
      rcases btStrAct_gen K T s₁ h₁ with ⟨hE₁, hAf₁, hAt₁, hmk₁⟩
      let fK : btStrSpace K s₁ →ₗ[K] btStrSpace K s :=
        { toFun := fun v q => ∑ p, v p * A p q
          map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => funext fun _ => by simp [Finset.mul_sum, mul_assoc] }
      rcases hmk₁ fK ⟨fun j v => funext fun q => by
        dsimp [fK]; rw [hE]; simp only [hE₁]
        by_cases hq : ds q.1 = btD0s T j
        · rw [if_pos hq]; refine Finset.sum_congr rfl fun p _ => ?_
          by_cases ha : A p q = 0; · simp [ha]
          · rw [if_pos ((hAd p q ha).trans hq)]
        · rw [if_neg hq]; refine Finset.sum_eq_zero fun p _ => ?_
          by_cases ha : A p q = 0; · simp [ha]
          · rw [if_neg fun h => hq ((hAd p q ha).symm.trans h), zero_mul],
        fun d v => funext fun q => by
          have hbas : ∀ p : Fin (s₁.2.length + 1),
              fK (btA K T d • Pi.single p 1) q = (btA K T d • fK (Pi.single p 1)) q := fun p => by
            have hfp : ∀ q', fK (Pi.single p 1) q' = A p q' := fun q' => by
              dsimp [fK]; rw [Finset.sum_eq_single p
                (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp)]; simp
            cases hc : btColor T d.fst
            · rw [hAf d _ q hc]; dsimp [fK]; rcases hAf_l p q with ⟨h1, h2⟩
              by_cases hp : ∃ hp' : p.1 < s₁.2.length, s₁.2[p.1]'hp' = false ∧
                  d = btDarts T s₁.1 s₁.2 (p.1 + 1)
              · rcases hp with ⟨hp', hbf, hdd⟩
                rw [Finset.sum_eq_single ⟨p.1 + 1, by omega⟩ (fun r _ hr => by
                  rw [hAf₁ d _ r hc]; split_ifs with u1 u2
                  · rw [Pi.single_eq_of_ne fun he => hr (Fin.ext (by
                      have := congrArg Fin.val he; dsimp at this ⊢; omega)), zero_mul]
                  · simp
                  · simp) (by simp)]
                rw [hAf₁ d _ _ hc, dif_pos (Nat.succ_pos p.1)]; dsimp only [add_tsub_cancel_right]
                have hps : (Pi.single p (1 : K) : btStrSpace K s₁)
                    ⟨p.1 + 1 - 1, Nat.lt_trans hp' (Nat.lt_succ_self _)⟩ = 1 :=
                  Pi.single_eq_same p 1
                rw [if_pos ⟨hbf, hdd⟩, hps, one_mul, h1 hp' hbf, ← hdd]
                split_ifs; exacts [(hfp _).symm, rfl, rfl]
              · rw [Finset.sum_eq_zero fun r _ => by
                  rw [hAf₁ d _ r hc]; split_ifs with u1 u2
                  · rw [Pi.single_eq_of_ne fun he => hp (by
                      have hv := congrArg Fin.val he; dsimp at hv
                      exact ⟨by omega, by simpa [hv] using u2.1,
                        by simpa [show p.1 + 1 = r.1 by omega] using u2.2⟩), zero_mul]
                  · simp
                  · simp]
                split_ifs with hq u
                · change 0 = fK (Pi.single p 1) _; rw [hfp]; symm; by_contra hnz
                  rcases h2 hq u.1 hnz with ⟨hlt, hbf, hdd⟩
                  exact hp ⟨hlt, hbf, u.2.trans hdd⟩
                · rfl
                · rfl
            · rw [hAt d _ q hc]; dsimp [fK]; rcases hAt_l p q with ⟨h1, h2⟩
              by_cases hp : ∃ hp' : 0 < p.1, s₁.2[p.1 - 1]'(by omega) = true ∧
                  d = (btDarts T s₁.1 s₁.2 (p.1 - 1)).symm
              · rcases hp with ⟨hp', hbt, hdd⟩
                rw [Finset.sum_eq_single ⟨p.1 - 1, by omega⟩ (fun r _ hr => by
                  rw [hAt₁ d _ r hc]; split_ifs with u1 u2
                  · rw [Pi.single_eq_of_ne fun he => hr (Fin.ext (by
                      have := congrArg Fin.val he; dsimp at this ⊢; omega)), zero_mul]
                  · simp
                  · simp) (by simp)]
                rw [hAt₁ d _ _ hc, dif_pos (by dsimp; omega)]; dsimp only
                rw [if_pos ⟨hbt, hdd⟩,
                  show (⟨p.1 - 1 + 1, by omega⟩ : Fin _) = p from Fin.ext (by dsimp; omega),
                  Pi.single_eq_same, one_mul, h1 hp' hbt]
                have hsym : ∀ x : T.tree.Dart,
                    (btDarts T s₁.1 s₁.2 (p.1 - 1) = x) ↔ (d = x.symm) := fun x =>
                  ⟨fun hx => hdd.trans (congrArg SimpleGraph.Dart.symm hx),
                   fun hx => SimpleGraph.Dart.symm_involutive.injective (hdd.symm.trans hx)⟩
                simp_rw [hsym]; split_ifs; exacts [(hfp _).symm, rfl, rfl]
              · rw [Finset.sum_eq_zero fun r _ => by
                  rw [hAt₁ d _ r hc]; split_ifs with u1 u2
                  · rw [Pi.single_eq_of_ne fun he => hp (by
                      have hv := congrArg Fin.val he; dsimp at hv
                      exact ⟨by omega, by simpa [show p.1 - 1 = r.1 by omega] using u2.1,
                        by simpa [show p.1 - 1 = r.1 by omega] using u2.2⟩), zero_mul]
                  · simp
                  · simp]
                split_ifs with hq u
                · change 0 = fK (Pi.single p 1) _; rw [hfp]; symm; by_contra hnz
                  rcases h2 hq u.1 hnz with ⟨hpos, hbt, hdd⟩
                  exact hp ⟨hpos, hbt, u.2.trans (congrArg SimpleGraph.Dart.symm hdd)⟩
                · rfl
                · rfl
          have hv : v = ∑ p, v p • Pi.single p (1 : K) := by ext p; simp [Pi.single_apply]
          conv_lhs => rw [hv]
          conv_rhs => rw [hv]
          simp [Finset.smul_sum, map_sum, smul_comm (btA K T d),
            Finset.sum_apply, hbas]⟩ with ⟨g, hg⟩
      exact ⟨g, fun v q => congrFun (hg v) q⟩
  let useR (p q : Fin (n + 1)) : Prop :=
    match btRightUp T s with
    | none => False
    | some sR => btRightLt (btRArm s.2 p.1) (btRArm s.2 q.1) ∧ (n ≤ sR.2.length ∨ p.1 ≤ sR.2.length)
  have hRLt_cons : ∀ b l₁ l₂, btRightLt (b :: l₁) (b :: l₂) ↔ btRightLt l₁ l₂ := fun b l₁ l₂ => by
    cases b <;> simp [btRightLt, btRightLe, btLeftLe]
  have huseR_step : ∀ (p q : Fin (n + 1)) (hp : p.1 < n) (hq : q.1 < n),
      s.2[p.1]'hp = s.2[q.1]'hq → (M p q ≠ 0 ∨ M ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ ≠ 0) →
      (useR p q ↔ useR ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩) :=
    fun p q hp hq hbs hnz => by
      dsimp only [useR]
      cases hR : btRightUp T s with
      | none => exact Iff.rfl
      | some sR =>
        have hlt_iff : btRightLt (btRArm s.2 p.1) (btRArm s.2 q.1) ↔
            btRightLt (btRArm s.2 (p.1 + 1)) (btRArm s.2 (q.1 + 1)) := by
          rw [show btRArm s.2 p.1 = s.2[p.1]'hp :: btRArm s.2 (p.1 + 1) from
                List.drop_eq_getElem_cons hp,
              show btRArm s.2 q.1 = s.2[q.1]'hq :: btRArm s.2 (q.1 + 1) from
                List.drop_eq_getElem_cons hq, hbs]
          exact hRLt_cons _ _ _
        refine and_congr hlt_iff ?_
        by_cases hge : n ≤ sR.2.length
        · simp [hge]
        · by_cases hpe : p.1 = sR.2.length
          · exfalso; dsimp only [btRightUp] at hR
            set kt := btTailRun true s.2; set dn := ds n
            have hnadd : ¬ kt + 1 < T.valency dn.snd := fun ha => by
              rw [if_pos ha] at hR; injection hR with e; subst e; simp at hge; omega
            rw [if_neg hnadd] at hR
            have hnkt : kt ≠ n := fun hk => by rw [if_pos hk] at hR; cases hR
            rw [if_neg hnkt] at hR; injection hR with e; subst e
            rw [List.length_take_of_le (by omega)] at hpe
            rcases btTailRun_spec true s.2 with ⟨hle_r, hall_r, hnx_r, _⟩
            have hpf : s.2[p.1]'hp = false :=
              (getElem_congr_idx (by omega)).trans (hnx_r (by change kt < n; omega))
            have hpt : ∀ t (ht : t < kt), s.2[p.1 + 1 + t]'(by omega) = true := fun t ht =>
              (getElem_congr_idx (by omega)).trans (hall_r t ht)
            have hqf : s.2[q.1]'hq = false := hbs.symm.trans hpf
            have hd_eq : ds (p.1 + 1) = ds (q.1 + 1) := by
              rcases hnz with h1 | h1
              · have h0 := hf2 p q hq hqf; dsimp only [M] at h0 h1; rw [h0] at h1
                split_ifs at h1 with hu
                · exact hu.2.choose_spec.2.symm
                · exact absurd rfl h1
              · exact hdart _ _ h1
            have hrun_snd : ∀ r ≤ kt, (ds (p.1 + 1 + r)).snd = (ds (p.1 + 1)).snd := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r ih =>
                intro hr; dsimp only [ds]
                rw [show p.1 + 1 + (r + 1) = (p.1 + 1 + r) + 1 by omega,
                  hd_step _ _ _ (by omega), hpt r (by omega)]; exact ih (by omega)
            have hd_snd : dn.snd = (ds (p.1 + 1)).snd := by
              simpa [dn, show p.1 + 1 + kt = n by omega] using hrun_snd kt le_rfl
            have hkt_max : kt + 1 = T.valency (ds (p.1 + 1)).snd := by
              rw [← hd_snd]
              by_cases h0 : kt = 0
              · have := (hval.2.1 dn.snd).2.2; omega
              · have := hs.2 (p.1 + 1) kt true (by omega) (by omega) hpt
                have h0' : kt < T.valency (ds (p.1 + 1)).snd := this
                rw [← hd_snd] at h0'; omega
            have hno_lt : ¬ btRightLt (btRArm s.2 (p.1 + 1)) (btRArm s.2 (q.1 + 1)) := fun hrl => by
              have hp_arm : btRArm s.2 (p.1 + 1) = List.replicate kt true :=
                List.ext_getElem (by simp [btRArm]; omega) fun t _ h2 => by
                  simp only [btRArm, List.getElem_drop, List.getElem_replicate]
                  exact hpt t (by simpa using h2)
              rw [hp_arm] at hrl
              have hrep_lt : ∀ r (l : List Bool), btRightLt (List.replicate r true) l →
                  ∃ hrl : r < l.length,
                    ∀ t (ht : t ≤ r), l[t]'(Nat.lt_of_le_of_lt ht hrl) = true := by
                intro r; induction r with
                | zero =>
                  intro l ⟨hle, hne⟩; cases l with
                  | nil => exact False.elim (hne (by simp [btRightLe, btLeftLe]))
                  | cons c cs =>
                    cases c
                    · exact False.elim hle
                    · exact ⟨Nat.succ_pos _, fun t ht => by
                        cases t with | zero => rfl | succ _ => omega⟩
                | succ r ih =>
                  intro l hl; cases l with
                  | nil => exact False.elim hl.1
                  | cons c cs =>
                    cases c
                    · exact False.elim hl.1
                    · rcases ih cs ((hRLt_cons true _ _).mp hl) with ⟨h1, h2⟩
                      exact ⟨Nat.succ_lt_succ h1, fun t ht => by
                        cases t with | zero => rfl | succ t => exact h2 t (by omega)⟩
              rcases hrep_lt kt (btRArm s.2 (q.1 + 1)) hrl with ⟨hql, hqt⟩
              simp only [btRArm, List.length_drop, List.getElem_drop] at hql hqt
              have hbad := hs.2 (q.1 + 1) (kt + 1) true (Nat.succ_pos _) (by omega)
                fun t ht => hqt t (by omega)
              have hbad' : kt + 1 < T.valency (ds (q.1 + 1)).snd := hbad
              rw [← hd_eq] at hbad'; omega
            have hrle : btRightLe (btRArm s.2 (p.1 + 1)) (btRArm s.2 (q.1 + 1)) := by
              rcases hnz with h1 | h1
              · have := (hord p q h1).2
                rwa [show btRArm s.2 p.1 = false :: btRArm s.2 (p.1 + 1) by
                       rw [← hpf]; exact List.drop_eq_getElem_cons hp,
                     show btRArm s.2 q.1 = false :: btRArm s.2 (q.1 + 1) by
                       rw [← hqf]; exact List.drop_eq_getElem_cons hq] at this
              · exact (hord _ _ h1).2
            have heq_a : btRArm s.2 (p.1 + 1) = btRArm s.2 (q.1 + 1) :=
              Classical.byContradiction fun hne => hno_lt ⟨hrle, fun h2 => hne
                (List.map_injective_iff.mpr
                  (fun a b h => by cases a <;> cases b <;> cases h <;> rfl) (hL_anti hrle h2))⟩
            have hl := congrArg List.length heq_a; simp only [btRArm, List.length_drop] at hl
            rcases hnz with h1 | h1
            · exact hneq p q h1 (Fin.ext (by omega))
            · exact hneq _ _ h1 (Fin.ext (by dsimp; omega))
          · constructor <;> (intro; omega)
  let MR : Fin (n + 1) → Fin (n + 1) → K := fun p q => if useR p q then M p q else 0
  let ML : Fin (n + 1) → Fin (n + 1) → K := fun p q => if useR p q then 0 else M p q
  have hM_prop : ∀ (P : Fin (n + 1) → Fin (n + 1) → Prop) [∀ p q, Decidable (P p q)],
      (∀ (p q : Fin (n + 1)) (hp : p.1 < n) (hq : q.1 < n), s.2[p.1]'hp = s.2[q.1]'hq →
        (M p q ≠ 0 ∨ M ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩ ≠ 0) →
        (P p q ↔ P ⟨p.1 + 1, by omega⟩ ⟨q.1 + 1, by omega⟩)) →
      let A : Fin (n + 1) → Fin (n + 1) → K := fun p q => if P p q then M p q else 0
      (∀ p (hp : p.1 < n) q, s.2[p.1]'hp = false → A ⟨p.1 + 1, by omega⟩ q =
        if hq : 0 < q.1 then if s.2[q.1 - 1]'(by omega) = false ∧ ds (p.1 + 1) = ds q.1 then
          A p ⟨q.1 - 1, by omega⟩ else 0 else 0) ∧
      (∀ p (hp : 0 < p.1) q, s.2[p.1 - 1]'(by omega) = true → A ⟨p.1 - 1, by omega⟩ q =
        if hq : q.1 < n then if s.2[q.1]'hq = true ∧ ds (p.1 - 1) = ds q.1 then
          A p ⟨q.1 + 1, by omega⟩ else 0 else 0) ∧
      (∀ (p q : Fin (n + 1)) (hq : 0 < q.1),
        s.2[q.1 - 1]'(by omega) = false → A p ⟨q.1 - 1, by omega⟩ ≠ 0 →
        ∃ hp : p.1 < n, s.2[p.1]'hp = false ∧ ds q.1 = ds (p.1 + 1)) ∧
      (∀ (p q : Fin (n + 1)) (hq : q.1 < n),
        s.2[q.1]'hq = true → A p ⟨q.1 + 1, by omega⟩ ≠ 0 →
        ∃ hp : 0 < p.1, s.2[p.1 - 1]'(by omega) = true ∧ ds q.1 = ds (p.1 - 1)) :=
    fun P _ hP => ⟨fun p hp q hbf => by
        have h0 := hf1 p hp q hbf
        by_cases hq : 0 < q.1
        · rw [dif_pos hq]; by_cases hu : s.2[q.1 - 1]'(by omega) = false ∧ ds (p.1 + 1) = ds q.1
          · rw [if_pos hu]; rw [dif_pos ⟨hq, hq, hu⟩] at h0
            by_cases hm : M p ⟨q.1 - 1, by omega⟩ = 0
            · have h0' : M ⟨p.1 + 1, _⟩ q = 0 := h0.trans hm
              simp only [h0', hm, ite_self]
            · have hq2 := q.2
              have hi := hP p ⟨q.1 - 1, by omega⟩ hp (by dsimp only; omega)
                (hbf.trans hu.1.symm) (Or.inl hm)
              rw [show (⟨q.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = q from
                Fin.ext (by dsimp; omega)] at hi
              have h0' : M ⟨p.1 + 1, _⟩ q = M p ⟨q.1 - 1, by omega⟩ := h0
              by_cases hpp : P p ⟨q.1 - 1, by omega⟩
              · have hp1 : P ⟨p.1 + 1, by omega⟩ q := hi.mp hpp
                simp only [hp1, hpp, ↓reduceIte, h0']
              · have hp1 : ¬ P ⟨p.1 + 1, by omega⟩ q := mt hi.mpr hpp
                simp only [hp1, hpp, ↓reduceIte]
          · rw [if_neg hu]
            have h0' : M ⟨p.1 + 1, by omega⟩ q = 0 := by
              rwa [dif_neg fun h => hu h.2.choose_spec] at h0
            simp only [h0', ite_self]
        · rw [dif_neg hq]
          have h0' : M ⟨p.1 + 1, by omega⟩ q = 0 := by rwa [dif_neg fun h => hq h.1] at h0
          simp only [h0', ite_self],
      fun p hp q hbt => by
        have h0 := ht1 p hp q hbt
        by_cases hq : q.1 < n
        · rw [dif_pos hq]; by_cases hu : s.2[q.1]'hq = true ∧ ds (p.1 - 1) = ds q.1
          · rw [if_pos hu]; rw [dif_pos ⟨hq, hq, hu⟩] at h0
            by_cases hm : M p ⟨q.1 + 1, by omega⟩ = 0
            · have h0' : M ⟨p.1 - 1, _⟩ q = 0 := h0.trans hm
              simp only [h0', hm, ite_self]
            · have hp2 := p.2
              have hpe : (⟨p.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by dsimp; omega)
              have hi := hP ⟨p.1 - 1, by omega⟩ q (by dsimp only; omega) hq (hbt.trans hu.1.symm)
                (Or.inr (by simpa [hpe] using hm))
              rw [hpe] at hi
              have h0' : M ⟨p.1 - 1, _⟩ q = M p ⟨q.1 + 1, by omega⟩ := h0
              by_cases hpp : P p ⟨q.1 + 1, by omega⟩
              · have hp1 : P ⟨p.1 - 1, by omega⟩ q := hi.mpr hpp
                simp only [hp1, hpp, ↓reduceIte, h0']
              · have hp1 : ¬ P ⟨p.1 - 1, by omega⟩ q := mt hi.mp hpp
                simp only [hp1, hpp, ↓reduceIte]
          · rw [if_neg hu]
            have h0' : M ⟨p.1 - 1, by omega⟩ q = 0 := by
              rwa [dif_neg fun h => hu h.2.choose_spec] at h0
            simp only [h0', ite_self]
        · rw [dif_neg hq]
          have h0' : M ⟨p.1 - 1, by omega⟩ q = 0 := by rwa [dif_neg fun h => hq h.1] at h0
          simp only [h0', ite_self],
      fun p q hq hbf hnz => by
        have hm : M p ⟨q.1 - 1, by omega⟩ ≠ 0 := fun h => hnz (by simp [h])
        have hq2 := q.2
        have h0 := hf2 p ⟨q.1 - 1, by omega⟩ (by dsimp only; omega) hbf
        dsimp only [M] at h0 hm; rw [h0] at hm
        split_ifs at hm with u
        · exact ⟨u.1, u.2.choose_spec.1,
            by simpa [show q.1 - 1 + 1 = q.1 by omega] using u.2.choose_spec.2⟩
        · exact absurd rfl hm,
      fun p q hq hbt hnz => by
        have hm : M p ⟨q.1 + 1, by omega⟩ ≠ 0 := fun h => hnz (by simp [h])
        have h0 := ht2 p ⟨q.1 + 1, by omega⟩ (Nat.succ_pos _)
          (by simpa only [Nat.add_sub_cancel] using hbt)
        dsimp only [M] at h0 hm; rw [h0] at hm
        split_ifs at hm with u
        · exact ⟨u.1, u.2.choose_spec.1, u.2.choose_spec.2⟩
        · exact absurd rfl hm⟩
  have hMR := hM_prop useR huseR_step
  have hML := hM_prop (fun p q => ¬ useR p q) (fun p q hp hq hb hn =>
    not_congr (huseR_step p q hp hq hb hn))
  have hML_eq : ∀ p q, (if ¬ useR p q then M p q else 0) = ML p q := fun p q => by
    dsimp [ML]; by_cases h : useR p q <;> simp [h]
  simp only [hML_eq] at hML
  have hex_αR : ∀ (sR : BTStr T) (hsR : btValid T sR) (hR : btRightUp T s = some sR),
      let _ := btStrModInst K T sR hsR
      ∃ g : btStrSpace K sR →ₗ[Alg] btStrSpace K s,
        ∀ x q, g (btFR K T hs hsR hR x) q = ∑ p, x p * MR p q := fun sR hsR hR => by
    let _ := btStrModInst K T sR hsR
    let dsR := btDarts T sR.1 sR.2
    by_cases hdel : sR.2.length < n
    · have hMR_hi : ∀ p q, sR.2.length < p.1 → MR p q = 0 := fun p q hp => by
        have hu : ¬ useR p q := by dsimp [useR]; rw [hR]; exact fun ⟨_, h⟩ => by omega
        exact if_neg hu
      have hsR_eq : sR = (s.1, s.2.take sR.2.length) := by
        dsimp only [btRightUp] at hR; split_ifs at hR with u1 u2
        · injection hR with e; subst e; simp at hdel; omega
        · injection hR with e; rw [← e]; congr 1; rw [List.length_take_of_le (by omega)]
      have hdR : ∀ k ≤ sR.2.length, dsR k = ds k := fun k hk => by
        dsimp [dsR]; conv_lhs => rw [hsR_eq]
        have := hd_ap1 s.1 (s.2.take sR.2.length) (s.2.drop sR.2.length) k
          (by rw [List.length_take_of_le (by omega)]; exact hk)
        rw [List.take_append_drop] at this; exact this.symm
      have hsR2 : sR.2 = s.2.take sR.2.length := congrArg Prod.snd hsR_eq
      have hbR : ∀ k (hk : k < sR.2.length), sR.2[k]'hk = s.2[k]'(by omega) := fun k hk =>
        (getElem_congr_coll hsR2).trans List.getElem_take
      let AR : Fin (sR.2.length + 1) → Fin (n + 1) → K := fun t q => MR ⟨t.1, by omega⟩ q
      rcases mkMat sR hsR AR
        (fun t q h => (hdR t.1 (by omega)).trans (hdart _ q fun h0 =>
          h (by dsimp only [AR, MR]; by_cases hu : useR ⟨t.1, by omega⟩ q
                · rw [if_pos hu]; exact h0
                · exact if_neg hu)))
        (fun t q => ⟨fun ht hb => by
            have h0 := hMR.1 ⟨t.1, by omega⟩ (by dsimp only; omega) q ((hbR t.1 ht).symm.trans hb)
            have hd1 : btDarts T sR.1 sR.2 (t.1 + 1) = ds (t.1 + 1) := hdR (t.1 + 1) (by omega)
            dsimp only [AR]; rw [hd1]; exact h0,
          fun hq hbf hnz => by
            rcases hMR.2.2.1 ⟨t.1, by omega⟩ q hq hbf hnz with ⟨hp, h1, h2⟩
            have hlt : t.1 < sR.2.length := Classical.byContradiction fun hge => by
              have h0 := hMR.1 ⟨t.1, by omega⟩ hp q h1
              rw [dif_pos hq, if_pos ⟨hbf, h2.symm⟩] at h0
              exact hnz (h0.symm.trans (hMR_hi ⟨t.1 + 1, by omega⟩ q (by dsimp; omega)))
            exact ⟨hlt, (hbR t.1 hlt).trans h1, h2.trans (hdR (t.1 + 1) (by omega)).symm⟩⟩)
        (fun t q => ⟨fun ht hb => by
            have ht2 := t.2
            have h0 := hMR.2.1 ⟨t.1, by omega⟩ ht q ((hbR (t.1 - 1) (by omega)).symm.trans hb)
            have hd1 : btDarts T sR.1 sR.2 (t.1 - 1) = ds (t.1 - 1) := hdR (t.1 - 1) (by omega)
            dsimp only [AR]; rw [hd1]; exact h0,
          fun hq hbt hnz => by
            have ht2 := t.2
            rcases hMR.2.2.2 ⟨t.1, by omega⟩ q hq hbt hnz with ⟨hp, h1, h2⟩
            have hp' : 0 < t.1 := hp
            exact ⟨hp', (hbR _ (by omega)).trans h1,
              h2.trans (hdR (t.1 - 1) (by omega)).symm⟩⟩)
        with ⟨g, hg⟩
      refine ⟨g, fun x q => ?_⟩
      rw [hg, show (∑ p : Fin (n + 1), x p * MR p q) =
          ∑ p : Fin (n + 1), if hp : p.1 ≤ sR.2.length then x p * MR p q else 0 from
          Finset.sum_congr rfl fun p _ => by
            by_cases hp : p.1 ≤ sR.2.length; · simp [hp]
            · rw [dif_neg hp, hMR_hi p q (by omega), mul_zero]]
      have hsub : (∑ t : Fin (sR.2.length + 1), btFR K T hs hsR hR x t * AR t q) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) => p.1 ≤ sR.2.length),
            x p * MR p q :=
        Finset.sum_bij (fun t _ => (⟨t.1, by omega⟩ : Fin (n + 1)))
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
          (fun p hp => ⟨⟨p.1, by have := (Finset.mem_filter.mp hp).2; omega⟩, Finset.mem_univ _,
            rfl⟩)
          (fun t _ => by
            rw [btFR_apply, dif_pos (show t.1 ≤ s.2.length from by change t.1 ≤ n; omega)])
      rw [hsub, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
    · -- `R = add`: `sR = (s.1, s.2 ++ true :: replicate (w₀ - 1) false)`
      let d₁ := btStep T (ds n) true; let w₀ := T.valency d₁.fst
      have hw₀ : 1 ≤ w₀ := (hval.2.1 d₁.fst).2.2
      have hsR_eq : sR = (s.1, s.2 ++ true :: List.replicate (w₀ - 1) false) := by
        dsimp only [btRightUp] at hR; split_ifs at hR with u1 u2
        · injection hR with e; exact e.symm
        · injection hR with e; subst e; exfalso; apply hdel
          rw [List.length_take_of_le (by omega)]; change n - 1 - _ < n
          have : 0 < n := by
            rcases Nat.eq_zero_or_pos n with h0 | hp
            · exfalso; apply u2; have := (btTailRun_spec true s.2).1
              change _ ≤ n at this; omega
            · exact hp
          omega
      have hnR : sR.2.length = n + w₀ := by
        rw [congrArg (fun z => z.2.length) hsR_eq]; simp; omega
      have hdR : ∀ k ≤ n, dsR k = ds k := fun k hk => by
        dsimp [dsR]; conv_lhs => rw [hsR_eq]; exact hd_ap1 s.1 s.2 _ k hk
      have hsR2 : sR.2 = s.2 ++ true :: List.replicate (w₀ - 1) false := congrArg Prod.snd hsR_eq
      have hbR_lo : ∀ k (hk : k < n), sR.2[k]'(by omega) = s.2[k]'hk := fun k hk =>
        (by simp only [hsR2, List.getElem_append_left hk])
      have hbR_n : sR.2[n]'(by omega) = true := by
        simp only [hsR2, n, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      have hbR_hi : ∀ k (hk : k < w₀ - 1), sR.2[n + 1 + k]'(by omega) = false := fun k hk => by
        have hge : s.2.length ≤ n + 1 + k := by change n ≤ n + 1 + k; omega
        refine (getElem_congr_coll hsR2).trans ?_
        rw [List.getElem_append_right hge]
        simp only [show n + 1 + k - s.2.length = k + 1 from by change n + 1 + k - n = k + 1; omega,
          List.getElem_cons_succ, List.getElem_replicate]
      have hdR_n1 : dsR (n + 1) = d₁ := by
        dsimp only [dsR]; rw [hd_step sR.1 sR.2 n (by omega)]
        change btStep T (dsR n) _ = d₁; rw [hdR n le_rfl, hbR_n]
      have hdR_fst : ∀ k ≤ w₀ - 1, (dsR (n + 1 + k)).fst = d₁.fst := by
        intro k; induction k with
        | zero => intro _; simp [hdR_n1]
        | succ k ih =>
          intro hk; dsimp only [dsR]
          rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega,
            hd_step _ _ _ (by omega), hbR_hi k (by omega)]; exact ih (by omega)
      let tailOk (k q : ℕ) : Prop :=
        ∃ hle : k + 1 ≤ q ∧ q ≤ n, dsR (n + 1 + k) = ds q ∧
          s.2[q - 1 - k]'(by omega) = true ∧
          ∀ r (hr : r < k), s.2[q - k + r]'(by omega) = false
      let AR : Fin (sR.2.length + 1) → Fin (n + 1) → K := fun t q =>
        if ht : t.1 ≤ n then MR ⟨t.1, by omega⟩ q
        else if h : tailOk (t.1 - (n + 1)) q.1 then
          MR ⟨n, Nat.lt_succ_self n⟩ ⟨q.1 - 1 - (t.1 - (n + 1)), by omega⟩ else 0
      rcases mkMat sR hsR AR
        (fun t q h => by
          dsimp only [AR] at h; split_ifs at h with ht hu
          · exact (hdR t.1 ht).trans (hdart _ q fun h0 =>
              h (by dsimp only [MR]; by_cases hu' : useR ⟨t.1, by omega⟩ q
                    · rw [if_pos hu']; exact h0
                    · exact if_neg hu'))
          · rcases hu with ⟨_, hd, _, _⟩
            simpa [show n + 1 + (t.1 - (n + 1)) = t.1 by omega] using hd
          · exact absurd rfl h)
        (fun t q => ⟨fun ht hbf => by
            by_cases hlt : t.1 < n
            · have h1 : AR ⟨t.1 + 1, by omega⟩ q = MR ⟨t.1 + 1, by omega⟩ q :=
                dif_pos (show t.1 + 1 ≤ n by omega)
              have h2 : ∀ q', AR t q' = MR ⟨t.1, by omega⟩ q' := fun _ => dif_pos (le_of_lt hlt)
              have hd1 : btDarts T sR.1 sR.2 (t.1 + 1) = ds (t.1 + 1) := hdR (t.1 + 1) (by omega)
              rw [h1, hd1]; simp only [h2]
              exact hMR.1 ⟨t.1, by omega⟩ hlt q ((hbR_lo t.1 hlt).symm.trans hbf)
            · have hgt : n < t.1 := lt_of_le_of_ne (by omega) fun he => by
                have hb' : sR.2[n]'(by omega) = false := (getElem_congr_idx he).trans hbf
                exact absurd (hb'.symm.trans hbR_n) Bool.false_ne_true
              set k := t.1 - (n + 1)
              have htk : t.1 = n + 1 + k := by omega
              have hk : k + 1 < w₀ := by omega
              have h1 : AR ⟨t.1 + 1, by omega⟩ q =
                  if h : tailOk (k + 1) q.1 then
                    MR ⟨n, Nat.lt_succ_self n⟩ ⟨q.1 - 1 - (k + 1), by omega⟩ else 0 := by
                dsimp only [AR]; rw [dif_neg (show ¬ t.1 + 1 ≤ n by omega)]
                have hk1 : t.1 + 1 - (n + 1) = k + 1 := by omega
                simp only [hk1]
              have h2 : ∀ q' : Fin (n + 1), AR t q' =
                  if h : tailOk k q'.1 then
                    MR ⟨n, Nat.lt_succ_self n⟩ ⟨q'.1 - 1 - k, by omega⟩ else 0 := fun q' => by
                dsimp only [AR]; rw [dif_neg (show ¬ t.1 ≤ n by omega)]
              rw [h1]; simp only [h2]
              by_cases hq : 0 < q.1
              · rw [dif_pos hq]
                by_cases hu : s.2[q.1 - 1]'(by omega) = false ∧ dsR (t.1 + 1) = ds q.1
                · rw [if_pos hu]
                  have hd_prev : dsR (n + 1 + k) = ds (q.1 - 1) := by
                    have h1 : btStep T (dsR (n + 1 + k)) false = btStep T (ds (q.1 - 1)) false := by
                      have ha : dsR (t.1 + 1) = btStep T (dsR (n + 1 + k)) false := by
                        rw [show dsR (t.1 + 1) = btStep T (dsR t.1) (sR.2[t.1]'ht) from
                          hd_step sR.1 sR.2 t.1 ht, hbf, congrArg dsR htk]
                      have hb : ds q.1 = btStep T (ds (q.1 - 1)) false := by
                        conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega]
                        exact (hd_step s.1 s.2 (q.1 - 1) (by omega)).trans (by rw [hu.1])
                      rw [← ha, ← hb]; exact hu.2
                    simpa [(btStep_spec T _ false).1] using
                      congrArg (fun x => btStepInv T x false) h1
                  have htk1 : t.1 + 1 = n + 1 + (k + 1) := by omega
                  have hiff : tailOk (k + 1) q.1 ↔ tailOk k (q.1 - 1) :=
                    ⟨fun ⟨h1, _, h3, h4⟩ => ⟨⟨by omega, by omega⟩, hd_prev,
                        (getElem_congr_idx (by omega)).trans h3,
                        fun r hr => (getElem_congr_idx (by omega)).trans (h4 r (by omega))⟩,
                     fun ⟨h1, _, h3, h4⟩ =>
                      ⟨⟨by omega, by omega⟩, (congrArg dsR htk1.symm).trans hu.2,
                        (getElem_congr_idx (by omega)).trans h3, fun r hr => by
                          by_cases hrk : r < k
                          · exact (getElem_congr_idx (by omega)).trans (h4 r hrk)
                          · exact (getElem_congr_idx (by omega)).trans hu.1⟩⟩
                  by_cases ho : tailOk k (q.1 - 1)
                  · rw [dif_pos (hiff.mpr ho), dif_pos ho]
                    exact congrArg _ (Fin.ext (by dsimp only; omega))
                  · rw [dif_neg (mt hiff.mp ho), dif_neg ho]
                · rw [if_neg hu]; refine dif_neg fun ⟨h1, h2, _, h4⟩ => hu ⟨?_, ?_⟩
                  · exact (getElem_congr_idx (by omega)).trans (h4 k (Nat.lt_succ_self k))
                  · exact (congrArg dsR (show t.1 + 1 = n + 1 + (k + 1) by omega)).trans h2
              · rw [dif_neg hq]; exact dif_neg fun ⟨h1, _⟩ => by omega,
          fun hq hbf hnz => by
            dsimp only [AR] at hnz; split_ifs at hnz with ht hu
            · rcases hMR.2.2.1 ⟨t.1, by omega⟩ q hq hbf hnz with ⟨hp, h1, h2⟩
              have hp' : t.1 < n := hp
              exact ⟨by omega, (hbR_lo t.1 hp').trans h1,
                h2.trans (hdR (t.1 + 1) (by omega)).symm⟩
            · set k := t.1 - (n + 1); have htk : t.1 = n + 1 + k := by omega
              rcases hu with ⟨h1, h2, _, h4⟩
              have hkw : k + 1 < w₀ := Classical.byContradiction fun hge => by
                have hke : k = w₀ - 1 := by omega
                have hall_f : ∀ r (hr : r < k + 1), s.2[q.1 - 1 - k + r]'(by omega) = false :=
                  fun r hr => by
                    by_cases hrk : r < k
                    · exact (getElem_congr_idx (by omega)).trans (h4 r hrk)
                    · exact (getElem_congr_idx (by omega)).trans hbf
                have hfst : ∀ r ≤ k, (ds (q.1 - 1 - r)).fst = (ds (q.1 - 1)).fst := by
                  intro r; induction r with
                  | zero => intro _; rfl
                  | succ r ih =>
                    intro hr
                    have hs0 := hd_step s.1 s.2 (q.1 - 1 - (r + 1)) (by omega)
                    rw [show q.1 - 1 - (r + 1) + 1 = q.1 - 1 - r by omega,
                      show s.2[q.1 - 1 - (r + 1)]'(by omega) = false by
                        convert h4 (k - 1 - r) (by omega) using 2; omega] at hs0
                    exact (congrArg (fun z : T.tree.Dart => z.fst) hs0).symm.trans (ih (by omega))
                have hbad := hs.2 (q.1 - 1 - k) (k + 1) false (Nat.succ_pos k) (by omega) hall_f
                have hvf : (ds (q.1 - 1 - k)).fst = d₁.fst :=
                  (hfst k le_rfl).trans ((congrArg (fun z : T.tree.Dart => z.fst) h2).symm.trans
                    (hdR_fst k (by omega)))
                dsimp only [btRunVert] at hbad; rw [if_neg Bool.false_ne_true, hvf] at hbad
                change k + 1 < w₀ at hbad; omega
              have hbt_f : sR.2[t.1]'(by omega) = false :=
                (getElem_congr_idx htk).trans (hbR_hi k (by omega))
              refine ⟨by omega, hbt_f, ?_⟩
              rw [hd_step sR.1 sR.2 t.1 (by omega), hbt_f, show btDarts T sR.1 sR.2 t.1 =
                dsR (n + 1 + k) from congrArg dsR htk, h2]
              conv_lhs => rw [show q.1 = (q.1 - 1) + 1 by omega]
              exact (hd_step s.1 s.2 (q.1 - 1) (by omega)).trans (by rw [hbf])
            · exact absurd rfl hnz⟩)
        (fun t q => ⟨fun ht hbt => by
            by_cases hle : t.1 ≤ n
            · have h1 : AR ⟨t.1 - 1, by omega⟩ q = MR ⟨t.1 - 1, by omega⟩ q :=
                dif_pos (show t.1 - 1 ≤ n by omega)
              have h2 : ∀ q', AR t q' = MR ⟨t.1, by omega⟩ q' := fun _ => dif_pos hle
              have hd1 : btDarts T sR.1 sR.2 (t.1 - 1) = ds (t.1 - 1) := hdR (t.1 - 1) (by omega)
              rw [h1, hd1]; simp only [h2]
              exact hMR.2.1 ⟨t.1, by omega⟩ ht q ((hbR_lo _ (by omega)).symm.trans hbt)
            · have ht2 := t.2
              have hte : t.1 = n + 1 := Classical.byContradiction fun hne =>
                Bool.false_ne_true ((hbR_hi (t.1 - 1 - (n + 1)) (by omega)).symm.trans
                  ((getElem_congr_idx (by omega)).trans hbt))
              have h1 : AR ⟨t.1 - 1, by omega⟩ q = MR ⟨n, Nat.lt_succ_self n⟩ q := by
                dsimp only [AR]; rw [dif_pos (show t.1 - 1 ≤ n by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              have h2 : ∀ q' : Fin (n + 1), AR t q' =
                  if h : tailOk 0 q'.1 then
                    MR ⟨n, Nat.lt_succ_self n⟩ ⟨q'.1 - 1, by omega⟩ else 0 := fun q' => by
                dsimp only [AR]; rw [dif_neg (show ¬ t.1 ≤ n by omega)]
                have hz : t.1 - (n + 1) = 0 := by omega
                simp only [hz, tsub_zero]
              have hd1 : btDarts T sR.1 sR.2 (t.1 - 1) = ds n := by
                rw [show t.1 - 1 = n by omega]; exact hdR n le_rfl
              rw [h1, hd1]; simp only [h2]
              by_cases hq : q.1 < n
              · rw [dif_pos hq]; by_cases hu : s.2[q.1]'hq = true ∧ ds n = ds q.1
                · rw [if_pos hu, dif_pos ⟨⟨Nat.succ_pos _, by omega⟩, by
                    rw [hdR_n1]; dsimp only [d₁, ds]
                    rw [hd_step s.1 s.2 q.1 hq, hu.1]; exact congrArg (btStep T · true) hu.2,
                    (getElem_congr_idx (by omega)).trans hu.1,
                    fun _ hr => absurd hr (Nat.not_lt_zero _)⟩]
                  exact congrArg (MR ⟨n, Nat.lt_succ_self n⟩) (Fin.ext (by dsimp only; omega))
                · rw [if_neg hu]; by_contra hnz
                  have hm : M ⟨n, Nat.lt_succ_self n⟩ q ≠ 0 := fun h0 => hnz (by simp [MR, h0])
                  have hur : useR ⟨n, Nat.lt_succ_self n⟩ q :=
                    Classical.byContradiction fun h0 => hnz (by simp [MR, h0])
                  dsimp only [useR] at hur; rw [hR] at hur
                  rcases hur.1 with ⟨hrle, _⟩
                  have hqt : s.2[q.1]'hq = true := by
                    rw [show btRArm s.2 n = [] by simp [btRArm, n],
                      show btRArm s.2 q.1 = s.2[q.1]'hq :: btRArm s.2 (q.1 + 1) from
                        List.drop_eq_getElem_cons hq] at hrle
                    cases hb : s.2[q.1]'hq; · rw [hb] at hrle; simp [btRightLe, btLeftLe] at hrle
                    · rfl
                  exact hu ⟨hqt, hdart _ q hm⟩
              · rw [dif_neg hq]; by_contra hnz
                have hur : useR ⟨n, Nat.lt_succ_self n⟩ q :=
                  Classical.byContradiction fun h0 => hnz (by simp [MR, h0])
                dsimp only [useR] at hur; rw [hR] at hur
                exact hur.1.2 (by simp [btRArm, n, show q.1 = n by omega, btRightLe, btLeftLe]),
          fun hq hbt hnz => by
            dsimp only [AR] at hnz; split_ifs at hnz with ht hu
            · rcases hMR.2.2.2 ⟨t.1, by omega⟩ q hq hbt hnz with ⟨hp, h1, h2⟩
              exact ⟨hp, (hbR_lo _ (by omega)).trans h1, h2.trans (hdR _ (by omega)).symm⟩
            · rcases hu with ⟨_, _, h3, h4⟩
              by_cases hte : t.1 = n + 1
              · have hmnz : M ⟨n, Nat.lt_succ_self n⟩ q ≠ 0 := fun h0 => hnz (by
                  have hq' : (⟨q.1 + 1 - 1 - (t.1 - (n + 1)), by omega⟩ : Fin (n + 1)) = q :=
                    Fin.ext (by dsimp only; omega)
                  rw [hq']; dsimp only [MR]; by_cases hu' : useR ⟨n, Nat.lt_succ_self n⟩ q
                  · rw [if_pos hu']; exact h0
                  · exact if_neg hu')
                exact ⟨by omega, (getElem_congr_idx (by omega)).trans hbR_n,
                  (hdart _ q hmnz).symm.trans
                    (by rw [show t.1 - 1 = n by omega]; exact (hdR n le_rfl).symm)⟩
              · exfalso; have hf := h4 (t.1 - (n + 1) - 1) (by omega)
                exact Bool.false_ne_true
                  (((getElem_congr_idx (by omega)).trans hf).symm.trans hbt)
            · exact absurd rfl hnz⟩)
        with ⟨g, hg⟩
      refine ⟨g, fun x q => ?_⟩
      rw [hg]; simp only [btFR_apply]
      have hsub : (∑ p : Fin (n + 1), x p * MR p q) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (sR.2.length + 1) => t.1 ≤ n),
            (if ht : t.1 ≤ n then x ⟨t.1, by omega⟩ else 0) * AR t q :=
        Finset.sum_bij (fun p _ => (⟨p.1, by omega⟩ : Fin (sR.2.length + 1)))
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
          (fun t ht => ⟨⟨t.1, by have := (Finset.mem_filter.mp ht).2; omega⟩, Finset.mem_univ _,
            rfl⟩)
          (fun p _ => by dsimp only [AR]; rw [dif_pos (by omega), dif_pos (by omega)])
      rw [hsub, Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.1 ≤ n
      · have ht' : t.1 ≤ s.2.length := ht; simp [ht, ht']
      · have ht' : ¬ t.1 ≤ s.2.length := ht; simp [ht, ht']
  -- Vanishing of `ML p q` on a maximal leading `false`-run `kf + 1 = T.valency s.1.fst`:
  let kf := btLeadRun false s.2
  rcases btLeadRun_spec false s.2 with ⟨hkf_le, hkf_all, hkf_nx, _⟩
  have hML_kf : kf + 1 = T.valency s.1.fst → ∀ p q, p.1 ≤ kf → ML p q = 0 :=
    fun hmax p q hpk => by
      by_contra hnz
      have hm : M p q ≠ 0 := fun h0 => hnz (by simp [ML, h0])
      have hnuR : ¬ useR p q := fun h0 => hnz (by simp [ML, h0])
      by_cases hlt : p.1 < kf
      · have hpf : s.2[p.1]'(by omega) = false := hkf_all p.1 hlt
        rcases hR : btRightUp T s with _ | sR
        · dsimp only [btRightUp] at hR; split_ifs at hR with u1 u2
          have hpt := (btTailRun_spec true s.2).2.1 (p.1 - (n - btTailRun true s.2))
            (by omega)
          exact Bool.false_ne_true (hpf.symm.trans ((getElem_congr_idx (by omega)).trans hpt))
        · have hle_R : n ≤ sR.2.length ∨ p.1 ≤ sR.2.length := by
            dsimp only [btRightUp] at hR; split_ifs at hR with u1 u2
            · injection hR with e; subst e; left; simp [n]
            · injection hR with e; subst e; right
              rw [List.length_take_of_le (by omega)]
              by_contra hgt
              have hle_r' : btTailRun true s.2 ≤ n := (btTailRun_spec true s.2).1
              have hpt := (btTailRun_spec true s.2).2.1 (p.1 - (n - btTailRun true s.2))
                (by omega)
              exact Bool.false_ne_true
                (hpf.symm.trans ((getElem_congr_idx (by omega)).trans hpt))
          have hnlt : ¬ btRightLt (btRArm s.2 p.1) (btRArm s.2 q.1) := fun hl =>
            hnuR (by dsimp [useR]; rw [hR]; exact ⟨hl, hle_R⟩)
          have heqa : btRArm s.2 p.1 = btRArm s.2 q.1 :=
            Classical.byContradiction fun hne => hnlt ⟨(hord p q hm).2, fun h2 => hne
              (List.map_injective_iff.mpr
                (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
                (hL_anti (hord p q hm).2 h2))⟩
          have hl := congrArg List.length heqa; simp only [btRArm, List.length_drop] at hl
          exact hneq p q hm (Fin.ext (by omega))
      · have hpe : p.1 = kf := by omega
        have hp_arm : btLArm s.2 p.1 = List.replicate kf false :=
          List.ext_getElem (by simp [btLArm, hpe]; omega) fun t _ h2 => by
            simp only [btLArm, hpe, List.getElem_reverse, List.length_take,
              List.getElem_take, List.getElem_replicate]
            exact hkf_all _ (by simp at h2; omega)
        have hle_a := (hord p q hm).1; rw [hp_arm] at hle_a
        have hrep_f : ∀ r (l : List Bool), btLeftLe (List.replicate r false) l →
            ∃ hrl : r ≤ l.length,
              (∀ t (ht : t < r), l[t]'(Nat.lt_of_lt_of_le ht hrl) = false) ∧
              (∀ h : r < l.length, l[r]'h = false) := by
          intro r; induction r with
          | zero =>
            intro l hl
            refine ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun h => ?_⟩
            cases l with
            | nil => exact absurd h (Nat.not_lt_zero _)
            | cons c cs =>
              cases c
              · rfl
              · exact False.elim (by change False at hl; exact hl)
          | succ r ih =>
            intro l hl; cases l with
            | nil => exact False.elim hl
            | cons c cs =>
              cases c
              · rcases ih cs hl with ⟨h1, h2, h3⟩
                exact ⟨Nat.succ_le_succ h1,
                  fun t ht => by cases t with | zero => rfl | succ t => exact h2 t (by omega),
                  fun h => h3 (Nat.lt_of_succ_lt_succ h)⟩
              · exact False.elim hl
        rcases hrep_f kf (btLArm s.2 q.1) hle_a with ⟨hql, hqf, hqnx⟩
        have hlen_q : (btLArm s.2 q.1).length = q.1 := by simp [btLArm]; omega
        rw [hlen_q] at hql
        have hlt_q : kf < q.1 := lt_of_le_of_ne hql fun hqe => hneq p q hm (Fin.ext (hpe.trans hqe))
        have hall_q : ∀ t (ht : t < kf + 1), s.2[q.1 - 1 - kf + t]'(by omega) = false :=
          fun t ht => by
            by_cases h0 : t = 0
            · subst h0; have := hqnx (by rw [hlen_q]; exact hlt_q)
              have hqm : q.1 ≤ s.2.length := by change q.1 ≤ n; omega
              simp only [btLArm, List.getElem_reverse, List.length_take,
                min_eq_left hqm, List.getElem_take, add_zero] at this ⊢
              exact this
            · have := hqf (kf - t) (by omega)
              have hqm : q.1 ≤ s.2.length := by change q.1 ≤ n; omega
              simp only [btLArm, List.getElem_reverse, List.length_take,
                min_eq_left hqm, List.getElem_take] at this
              exact (getElem_congr_idx (by omega)).trans this
        have hfst_k : ∀ r ≤ kf, (ds r).fst = s.1.fst := by
          intro r; induction r with
          | zero => intro _; simp [ds, btDarts]
          | succ r ih =>
            intro hr; dsimp only [ds]
            rw [hd_step s.1 s.2 r (by omega), hkf_all r (by omega)]; exact ih (by omega)
        have hfst_q : ∀ r ≤ kf + 1, (ds (q.1 - r)).fst = (ds q.1).fst := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ih =>
            intro hr; have hs0 := hd_step s.1 s.2 (q.1 - (r + 1)) (by omega)
            rw [show q.1 - (r + 1) + 1 = q.1 - r by omega,
              show s.2[q.1 - (r + 1)]'(by omega) = false by
                convert hall_q (kf - r) (by omega) using 2; omega] at hs0
            exact (congrArg (fun z : T.tree.Dart => z.fst) hs0).symm.trans (ih (by omega))
        have hbad := hs.2 (q.1 - 1 - kf) (kf + 1) false (Nat.succ_pos kf) (by omega) hall_q
        have hdq : (ds q.1).fst = s.1.fst := by
          have hd0 : ds q.1 = ds kf := (hdart p q hm).symm.trans (congrArg ds hpe)
          rw [hd0]; exact hfst_k kf le_rfl
        have hvf : (ds (q.1 - 1 - kf)).fst = s.1.fst :=
          (congrArg (fun z : T.tree.Dart => z.fst)
            (congrArg ds (show q.1 - 1 - kf = q.1 - (kf + 1) by omega))).trans
            ((hfst_q (kf + 1) le_rfl).trans hdq)
        dsimp only [btRunVert] at hbad; rw [if_neg Bool.false_ne_true, hvf] at hbad; omega
  have hex_αL : ∀ (sL : BTStr T) (hsL : btValid T sL) (hL : btLeftDown T s = some sL),
      let _ := btStrModInst K T sL hsL
      ∃ g : btStrSpace K sL →ₗ[Alg] btStrSpace K s,
        ∀ x q, g (btFL K T hs hsL hL x) q = ∑ p, x p * ML p q := fun sL hsL hL => by
    let _ := btStrModInst K T sL hsL
    let dsL := btDarts T sL.1 sL.2
    by_cases hmax : kf + 1 = T.valency s.1.fst
    · -- `L = del`: `sL = (ds (kf + 1), s.2.drop (kf + 1))`
      have hkfn : kf ≠ n := fun he => by
        dsimp [btLeftDown] at hL; rw [if_pos hmax, if_pos he] at hL; cases hL
      have hsL_eq : sL = (ds (kf + 1), s.2.drop (kf + 1)) := by
        dsimp only [btLeftDown] at hL; rw [if_pos hmax, if_neg hkfn] at hL
        injection hL with e; exact e.symm
      let off := kf + 1
      have hnL : sL.2.length = n - off := by
        rw [congrArg (fun z => z.2.length) hsL_eq]; simp [n, off]
      have hsL2 : sL.2 = s.2.drop off := congrArg Prod.snd hsL_eq
      have hdL : ∀ k ≤ sL.2.length, dsL k = ds (off + k) := fun k _ => by
        have hsL1 : sL.1 = ds off := congrArg Prod.fst hsL_eq
        have h0 := hd_ap2 s.1 (s.2.take off) (s.2.drop off) k
        have hlt : (s.2.take off).length = off := List.length_take_of_le (by omega)
        have h2 := hd_ap1 s.1 (s.2.take off) (s.2.drop off) off (by omega)
        rw [List.take_append_drop] at h0 h2; rw [hlt, ← h2] at h0
        have h1 : btDarts T sL.1 sL.2 k = btDarts T (ds off) (s.2.drop off) k := by
          rw [hsL1, hsL2]
        exact h1.trans h0.symm
      have hbL : ∀ k (hk : k < sL.2.length), sL.2[k]'hk = s.2[off + k]'(by omega) := fun k hk =>
        (getElem_congr_coll hsL2).trans List.getElem_drop
      let AL : Fin (sL.2.length + 1) → Fin (n + 1) → K := fun t q => ML ⟨off + t.1, by omega⟩ q
      rcases mkMat sL hsL AL
        (fun t q h => (hdL t.1 (by omega)).trans (hdart _ q fun h0 =>
          h (by dsimp only [AL, ML]; by_cases hu' : useR ⟨off + t.1, by omega⟩ q
                · exact if_pos hu'
                · rw [if_neg hu']; exact h0)))
        (fun t q => ⟨fun ht hbf => by
            have h0 := hML.1 ⟨off + t.1, by omega⟩ (by dsimp only; omega) q
              ((hbL t.1 ht).symm.trans hbf)
            have hd1 : btDarts T sL.1 sL.2 (t.1 + 1) = ds (off + t.1 + 1) :=
              (hdL (t.1 + 1) (by omega)).trans (congrArg ds (by omega))
            dsimp only [AL]; rw [hd1]; exact h0,
          fun hq hbf hnz => by
            rcases hML.2.2.1 ⟨off + t.1, by omega⟩ q hq hbf hnz with ⟨hp, h1, h2⟩
            have hp' : off + t.1 < n := hp
            exact ⟨by omega, (hbL t.1 (by omega)).trans h1,
              h2.trans ((congrArg ds (by dsimp only; omega)).trans
                (hdL (t.1 + 1) (by omega)).symm)⟩⟩)
        (fun t q => ⟨fun ht hbt => by
            rw [show btDarts T sL.1 sL.2 (t.1 - 1) = ds (off + (t.1 - 1)) from
              hdL (t.1 - 1) (by omega)]
            simpa only [AL, show off + (t.1 - 1) = off + t.1 - 1 by omega] using
              hML.2.1 ⟨off + t.1, by omega⟩ (by dsimp; omega) q
                (by simpa [show off + t.1 - 1 = off + (t.1 - 1) by omega] using
                  (hbL (t.1 - 1) (by omega)).symm.trans hbt),
          fun hq hbt hnz => by
            rcases hML.2.2.2 ⟨off + t.1, by omega⟩ q hq hbt hnz with ⟨hp, h1, h2⟩
            have htp : 0 < t.1 := Classical.byContradiction fun ht0 => by
              have h0 := hML.2.1 ⟨off + t.1, by omega⟩ hp q h1
              rw [dif_pos hq, if_pos ⟨hbt, h2.symm⟩] at h0
              exact hnz (h0.symm.trans
                (hML_kf hmax ⟨off + t.1 - 1, by omega⟩ q (by dsimp [off]; omega)))
            exact ⟨htp, (hbL (t.1 - 1) (by omega)).trans
                (by simpa [show off + (t.1 - 1) = off + t.1 - 1 by omega] using h1),
              h2.trans ((congrArg ds (by dsimp only; omega)).trans
                (hdL (t.1 - 1) (by omega)).symm)⟩⟩)
        with ⟨g, hg⟩
      refine ⟨g, fun x q => ?_⟩
      rw [hg]
      have hsub : (∑ t : Fin (sL.2.length + 1), btFL K T hs hsL hL x t * AL t q) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) => off ≤ p.1), x p * ML p q :=
        Finset.sum_bij (fun t _ => (⟨off + t.1, by omega⟩ : Fin (n + 1)))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun p hp => ⟨⟨p.1 - off, by have := (Finset.mem_filter.mp hp).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hp).2; dsimp; omega)⟩)
          (fun t _ => by
            rw [btFL_apply, dif_pos (show sL.2.length < n by omega)]
            congr 2; exact Fin.ext (by dsimp; change n - sL.2.length + t.1 = _; omega))
      rw [hsub, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : off ≤ p.1
      · exact if_pos hp
      · rw [if_neg hp, hML_kf hmax p q (by omega), mul_zero]
    · -- `L = add`: `sL = (stepInv_true^[v₁ - 1] dp, replicate (v₁ - 1) true ++ false :: s.2)`
      let dp := btStepInv T s.1 false; let v₁ := T.valency dp.snd
      have hv₁ : 1 ≤ v₁ := (hval.2.1 dp.snd).2.2
      have hsL_eq : sL = ((fun x => btStepInv T x true)^[v₁ - 1] dp,
          List.replicate (v₁ - 1) true ++ false :: s.2) := by
        dsimp only [btLeftDown] at hL; rw [if_neg hmax] at hL; injection hL with e; exact e.symm
      have hnL : sL.2.length = v₁ + n := by
        rw [congrArg (fun z => z.2.length) hsL_eq]; simp [n]; omega
      have hsL2 : sL.2 = List.replicate (v₁ - 1) true ++ false :: s.2 := congrArg Prod.snd hsL_eq
      have hbL_lo : ∀ k (hk : k < v₁ - 1), sL.2[k]'(by omega) = true := fun k hk => by
        have hlt : k < (List.replicate (v₁ - 1) true).length := by simp [hk]
        refine (getElem_congr_coll hsL2).trans ?_
        rw [List.getElem_append_left hlt]; simp
      have hbL_m : sL.2[v₁ - 1]'(by omega) = false := by
        have hge : (List.replicate (v₁ - 1) true).length ≤ v₁ - 1 := by simp
        refine (getElem_congr_coll hsL2).trans ?_
        rw [List.getElem_append_right hge]; simp
      have hbL_hi : ∀ k (hk : k < n), sL.2[v₁ + k]'(by omega) = s.2[k]'hk := fun k hk => by
        have hge : (List.replicate (v₁ - 1) true).length ≤ v₁ + k := by simp; omega
        refine (getElem_congr_coll hsL2).trans ?_
        rw [List.getElem_append_right hge]
        simp [show v₁ + k - (v₁ - 1) = k + 1 by omega]
      have hdL_m : dsL (v₁ - 1) = dp := by
        dsimp [dsL]; conv_lhs => rw [hsL_eq]
        rw [hd_ap1 _ (List.replicate (v₁ - 1) true) _ (v₁ - 1) (by simp), hd_rep]
        have hcan : ∀ r (x : T.tree.Dart),
            (fun y => btStep T y true)^[r] ((fun y => btStepInv T y true)^[r] x) = x := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ih =>
            intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
              ih, (btStep_spec T x true).2.1]
        exact hcan (v₁ - 1) dp
      have hdL_v : dsL v₁ = s.1 := by
        dsimp only [dsL]; rw [show v₁ = (v₁ - 1) + 1 by omega,
          hd_step sL.1 sL.2 (v₁ - 1) (by omega), hbL_m]
        change btStep T (dsL (v₁ - 1)) false = s.1
        rw [hdL_m]; exact (btStep_spec T s.1 false).2.1
      have hdL_hi : ∀ k ≤ n, dsL (v₁ + k) = ds k := by
        intro k; induction k with
        | zero => intro _; rw [add_zero]; exact hdL_v.trans (by simp [ds, btDarts])
        | succ k ih =>
          intro hk; dsimp only [dsL, ds]
          rw [show v₁ + (k + 1) = (v₁ + k) + 1 by omega,
            hd_step sL.1 sL.2 (v₁ + k) (by omega), hbL_hi k (by omega),
            hd_step s.1 s.2 k (by omega)]
          exact congrArg (btStep T · _) (ih (by omega))
      have hdL_snd : ∀ k ≤ v₁ - 1, (dsL (v₁ - 1 - k)).snd = dp.snd := by
        intro k; induction k with
        | zero => intro _; simp [hdL_m]
        | succ k ih =>
          intro hk; have hs0 := hd_step sL.1 sL.2 (v₁ - 1 - (k + 1)) (by omega)
          rw [show v₁ - 1 - (k + 1) + 1 = v₁ - 1 - k by omega,
            hbL_lo (v₁ - 1 - (k + 1)) (by omega)] at hs0
          exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
      let headOk (k q : ℕ) : Prop :=
        ∃ hlt : q + k < n, dsL (v₁ - 1 - k) = ds q ∧
          s.2[q + k]'(by omega) = false ∧
          ∀ r (hr : r < k), s.2[q + r]'(by omega) = true
      let AL : Fin (sL.2.length + 1) → Fin (n + 1) → K := fun t q =>
        if ht : v₁ ≤ t.1 then ML ⟨t.1 - v₁, by omega⟩ q
        else if h : headOk (v₁ - 1 - t.1) q.1 then
          ML 0 ⟨q.1 + 1 + (v₁ - 1 - t.1), by have := h.1; omega⟩ else 0
      rcases mkMat sL hsL AL
        (fun t q h => by
          dsimp only [AL] at h; split_ifs at h with ht hu
          · rw [show btDarts T sL.1 sL.2 t.1 = ds (t.1 - v₁) from by
              simpa only [show v₁ + (t.1 - v₁) = t.1 by omega] using hdL_hi (t.1 - v₁) (by omega)]
            exact hdart _ q fun h0 => h (by
              dsimp only [ML]
              by_cases hu' : useR ⟨t.1 - v₁, by omega⟩ q
              · exact if_pos hu'
              · rw [if_neg hu']; exact h0)
          · rcases hu with ⟨_, hd, _, _⟩
            simpa [show v₁ - 1 - (v₁ - 1 - t.1) = t.1 by omega] using hd
          · exact absurd rfl h)
        (fun t q => ⟨fun ht hbf => by
            by_cases hge : v₁ ≤ t.1
            · have h1 : AL ⟨t.1 + 1, by omega⟩ q = ML ⟨t.1 - v₁ + 1, by omega⟩ q := by
                dsimp only [AL]; rw [dif_pos (show v₁ ≤ t.1 + 1 by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              have h2 : ∀ q', AL t q' = ML ⟨t.1 - v₁, by omega⟩ q' := fun _ => dif_pos hge
              have hd1 : btDarts T sL.1 sL.2 (t.1 + 1) = ds (t.1 - v₁ + 1) :=
                (congrArg dsL (show t.1 + 1 = v₁ + (t.1 - v₁ + 1) by omega)).trans
                  (hdL_hi (t.1 - v₁ + 1) (by omega))
              rw [h1, hd1]; simp only [h2]
              exact hML.1 ⟨t.1 - v₁, by omega⟩ (by dsimp only; omega) q
                ((hbL_hi (t.1 - v₁) (by omega)).symm.trans
                  ((getElem_congr_idx (by omega)).trans hbf))
            · have hte : t.1 = v₁ - 1 := Classical.byContradiction fun hne =>
                Bool.false_ne_true (hbf.symm.trans (hbL_lo t.1 (by omega)))
              have h1 : AL ⟨t.1 + 1, by omega⟩ q = ML 0 q := by
                dsimp only [AL]; rw [dif_pos (show v₁ ≤ t.1 + 1 by omega)]
                exact congrArg (ML · q) (Fin.ext (show t.1 + 1 - v₁ = 0 by omega))
              have h2 : ∀ q' : Fin (n + 1), AL t q' =
                  if h : headOk 0 q'.1 then ML 0 ⟨q'.1 + 1, by have := h.1; omega⟩ else 0 :=
                fun q' => by
                  dsimp only [AL]; rw [dif_neg hge]
                  have hz : v₁ - 1 - t.1 = 0 := by omega
                  simp only [hz, add_zero]
              have hd1 : btDarts T sL.1 sL.2 (t.1 + 1) = s.1 :=
                (congrArg dsL (by omega)).trans hdL_v
              rw [h1, hd1]; simp only [h2]
              by_cases hq : 0 < q.1
              · rw [dif_pos hq]
                by_cases hu : s.2[q.1 - 1]'(by omega) = false ∧ s.1 = ds q.1
                · rw [if_pos hu, dif_pos ⟨by omega, by
                    have h1 : btStep T dp false = btStep T (ds (q.1 - 1)) false := by
                      rw [(btStep_spec T s.1 false).2.1, hu.2, ← hu.1,
                        ← hd_step s.1 s.2 (q.1 - 1) (by omega), show q.1 - 1 + 1 = q.1 by omega]
                    rw [Nat.sub_zero, hdL_m]
                    simpa [(btStep_spec T _ false).1] using
                      congrArg (fun x => btStepInv T x false) h1,
                    by simpa using hu.1, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩]
                  congr 2; exact Fin.ext (by dsimp; omega)
                · rw [if_neg hu]; by_contra hnz
                  have hm : M 0 q ≠ 0 := fun h0 => hnz (by simp [ML, h0])
                  have hle_a := (hord 0 q hm).1
                  have hqf : s.2[q.1 - 1]'(by omega) = false := by
                    have hlen : (btLArm s.2 q.1).length = q.1 := by simp [btLArm]; omega
                    rcases ha : btLArm s.2 q.1 with _ | ⟨c, cs⟩
                    · rw [ha] at hlen; simp at hlen; omega
                    · rw [show btLArm s.2 (0 : Fin (n + 1)).1 = [] by simp [btLArm],
                        ha] at hle_a
                      have hcf : c = false := by
                        cases c with
                        | false => rfl
                        | true => exact False.elim hle_a
                      have h0 : (btLArm s.2 q.1)[0]'(by rw [hlen]; exact hq) = false := by
                        simp [ha, hcf]
                      have hqm : q.1 ≤ s.2.length := by change q.1 ≤ n; omega
                      simp only [btLArm, List.getElem_reverse, List.length_take,
                        min_eq_left hqm, List.getElem_take] at h0
                      exact (getElem_congr_idx (by omega)).trans h0
                  exact hu ⟨hqf, (by simp [ds, btDarts] : s.1 = ds 0).trans (hdart 0 q hm)⟩
              · rw [dif_neg hq]; by_contra hnz
                exact hneq 0 q (fun h0 => hnz (by simp [ML, h0]))
                  (Fin.ext (show (0 : ℕ) = q.1 by omega)),
          fun hq hbf hnz => by
            dsimp only [AL] at hnz; split_ifs at hnz with ht hu
            · rcases hML.2.2.1 ⟨t.1 - v₁, by omega⟩ q hq hbf hnz with ⟨hp, h1, h2⟩
              have hp' : t.1 - v₁ < n := hp
              exact ⟨by omega,
                ((getElem_congr_idx (by omega)).trans (hbL_hi (t.1 - v₁) hp')).trans h1,
                h2.trans ((hdL_hi (t.1 - v₁ + 1) (by omega)).symm.trans
                  (congrArg dsL (by omega)))⟩
            · rcases hu with ⟨_, _, h3, h4⟩
              by_cases hte : t.1 = v₁ - 1
              · have hq1 : (⟨q.1 - 1 + 1 + (v₁ - 1 - t.1), by omega⟩ : Fin (n + 1)) = q :=
                  Fin.ext (by dsimp only; omega)
                rw [hq1] at hnz
                have hm0 : M 0 q ≠ 0 := fun h0 => hnz (by simp [ML, h0])
                exact ⟨by omega, (getElem_congr_idx hte).trans hbL_m,
                  (hdart 0 q hm0).symm.trans ((by simp [ds, btDarts] : ds 0 = s.1).trans
                    (hdL_v.symm.trans (congrArg dsL (by omega))))⟩
              · exfalso; have htr := h4 0 (by omega)
                simp only [add_zero] at htr; exact Bool.false_ne_true (hbf.symm.trans htr)
            · exact absurd rfl hnz⟩)
        (fun t q => ⟨fun ht hbt => by
            by_cases hgt : v₁ < t.1
            · have h1 : AL ⟨t.1 - 1, by omega⟩ q = ML ⟨t.1 - v₁ - 1, by omega⟩ q := by
                dsimp only [AL]; rw [dif_pos (show v₁ ≤ t.1 - 1 by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              have h2 : ∀ q', AL t q' = ML ⟨t.1 - v₁, by omega⟩ q' :=
                fun _ => dif_pos (by omega)
              have hd1 : btDarts T sL.1 sL.2 (t.1 - 1) = ds (t.1 - v₁ - 1) :=
                (congrArg dsL (by omega)).trans (hdL_hi (t.1 - v₁ - 1) (by omega))
              rw [h1, hd1]; simp only [h2]
              exact hML.2.1 ⟨t.1 - v₁, by omega⟩ (by dsimp only; omega) q
                ((hbL_hi (t.1 - v₁ - 1) (by omega)).symm.trans
                  ((getElem_congr_idx (by omega)).trans hbt))
            · have hlt' : v₁ - 1 < t.1 → v₁ ≤ t.1 := fun h => by omega
              have hlt : t.1 ≤ v₁ - 1 := by
                have hne : t.1 ≠ v₁ := fun he => by
                  have hb' : sL.2[v₁ - 1]'(by omega) = true :=
                    (getElem_congr_idx (by omega)).trans hbt
                  exact absurd (hbL_m.symm.trans hb') Bool.false_ne_true
                omega
              set k := v₁ - 1 - t.1
              have h1 : AL ⟨t.1 - 1, by omega⟩ q =
                  if h : headOk (k + 1) q.1 then
                    ML 0 ⟨q.1 + 1 + (k + 1), by have := h.1; omega⟩ else 0 := by
                dsimp only [AL]; rw [dif_neg (show ¬ v₁ ≤ t.1 - 1 by omega)]
                have hk1 : v₁ - 1 - (t.1 - 1) = k + 1 := by omega
                simp only [hk1]
              have h2 : ∀ q' : Fin (n + 1), AL t q' =
                  if h : headOk k q'.1 then
                    ML 0 ⟨q'.1 + 1 + k, by have := h.1; omega⟩ else 0 := fun q' => by
                dsimp only [AL]; rw [dif_neg (show ¬ v₁ ≤ t.1 by omega)]
              rw [h1]; simp only [h2]
              by_cases hq : q.1 < n
              · rw [dif_pos hq]
                by_cases hu : s.2[q.1]'hq = true ∧ dsL (t.1 - 1) = ds q.1
                · rw [if_pos hu]
                  have hd_nx : dsL (v₁ - 1 - k) = ds (q.1 + 1) := by
                    dsimp only [dsL, ds]
                    rw [show v₁ - 1 - k = (t.1 - 1) + 1 by omega,
                      hd_step sL.1 sL.2 (t.1 - 1) (by omega), hbt,
                      hd_step s.1 s.2 q.1 hq, hu.1]
                    exact congrArg (btStep T · true) hu.2
                  have hiff : headOk (k + 1) q.1 ↔ headOk k (q.1 + 1) :=
                    ⟨fun ⟨h1, _, h3, h4⟩ => ⟨by omega, hd_nx,
                        (getElem_congr_idx (by omega)).trans h3,
                        fun r hr => (getElem_congr_idx (by omega)).trans
                          (h4 (r + 1) (by omega))⟩,
                     fun ⟨h1, _, h3, h4⟩ => ⟨by omega,
                        (congrArg dsL (by omega)).trans hu.2,
                        (getElem_congr_idx (by omega)).trans h3, fun r0 hr => by
                          rcases r0 with _ | r0
                          · simpa only [add_zero] using hu.1
                          · exact (getElem_congr_idx (by omega)).trans (h4 r0 (by omega))⟩⟩
                  by_cases ho : headOk k (q.1 + 1)
                  · rw [dif_pos (hiff.mpr ho), dif_pos ho]
                    exact congrArg _ (Fin.ext (by dsimp only; omega))
                  · rw [dif_neg (mt hiff.mp ho), dif_neg ho]
                · rw [if_neg hu]; refine dif_neg fun ⟨h1, h2, _, h4⟩ => hu ⟨?_, ?_⟩
                  · simpa using h4 0 (Nat.succ_pos k)
                  · simpa [show v₁ - 1 - (k + 1) = t.1 - 1 by omega] using h2
              · rw [dif_neg hq]; exact dif_neg fun ⟨h1, _⟩ => by omega,
          fun hq hbt hnz => by
            dsimp only [AL] at hnz; split_ifs at hnz with ht hu
            · rcases hML.2.2.2 ⟨t.1 - v₁, by omega⟩ q hq hbt hnz with ⟨hp, h1, h2⟩
              have hp' : 0 < t.1 - v₁ := hp
              exact ⟨by omega,
                ((getElem_congr_idx (by omega)).trans (hbL_hi (t.1 - v₁ - 1) (by omega))).trans h1,
                h2.trans ((hdL_hi (t.1 - v₁ - 1) (by omega)).symm.trans
                  (congrArg dsL (by omega)))⟩
            · set k := v₁ - 1 - t.1; rcases hu with ⟨h1, h2, _, h4⟩
              have htp : 0 < t.1 := Classical.byContradiction fun ht0 => by
                have hke : k = v₁ - 1 := by omega
                have hall_t : ∀ r (hr : r < v₁), s.2[q.1 + r]'(by omega) = true := fun r hr => by
                  cases r with
                  | zero => simpa using hbt
                  | succ r => exact (getElem_congr_idx (by omega)).trans (h4 r (by omega))
                have hbad := hs.2 q.1 v₁ true (by omega) (by omega) hall_t
                have hvs : (ds q.1).snd = dp.snd := by
                  have hqs : (ds (q.1 + 1)).snd = (ds q.1).snd := by
                    dsimp only [ds]; rw [hd_step s.1 s.2 q.1 (by omega), hbt]
                    simpa [btStep] using (hval.2.2.1 (ds q.1).symm 1).1
                  have h2s : (dsL (v₁ - 1 - k)).snd = (ds q.1).snd :=
                    (congrArg (fun z : T.tree.Dart => z.snd) h2).trans hqs
                  exact h2s.symm.trans (hdL_snd k (by omega))
                dsimp only [btRunVert] at hbad; rw [if_pos rfl, hvs] at hbad
                change v₁ < v₁ at hbad; omega
              refine ⟨htp, hbL_lo (t.1 - 1) (by omega), ?_⟩
              have h1' : btStep T (ds q.1) true = btStep T (dsL (t.1 - 1)) true := by
                have ha : ds (q.1 + 1) = btStep T (ds q.1) true :=
                  (hd_step s.1 s.2 q.1 hq).trans (by rw [hbt])
                have hb : dsL (v₁ - 1 - k) = btStep T (dsL (t.1 - 1)) true := by
                  conv_lhs => rw [show v₁ - 1 - k = (t.1 - 1) + 1 by omega]
                  exact (hd_step sL.1 sL.2 (t.1 - 1) (by omega)).trans
                    (by rw [hbL_lo (t.1 - 1) (by omega)])
                rw [← ha, ← hb]; exact h2.symm
              simpa [(btStep_spec T _ true).1] using
                congrArg (fun x => btStepInv T x true) h1'
            · exact absurd rfl hnz⟩)
        with ⟨g, hg⟩
      refine ⟨g, fun x q => ?_⟩
      rw [hg]
      have hsub : (∑ p : Fin (n + 1), x p * ML p q) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (sL.2.length + 1) => v₁ ≤ t.1),
            btFL K T hs hsL hL x t * AL t q :=
        Finset.sum_bij (fun p _ => (⟨v₁ + p.1, by omega⟩ : Fin (sL.2.length + 1)))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun t ht => ⟨⟨t.1 - v₁, by have := (Finset.mem_filter.mp ht).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp ht).2; dsimp; omega)⟩)
          (fun p _ => by
            have hdiff : sL.2.length - n = v₁ := by omega
            rw [btFL_apply, dif_neg (show ¬ sL.2.length < n by omega)]
            have ha1 : AL ⟨v₁ + p.1, by omega⟩ q = ML p q := by
              dsimp only [AL]; rw [dif_pos (Nat.le_add_right v₁ p.1)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            rw [ha1, dif_pos (show sL.2.length - n ≤ v₁ + p.1 by omega)]
            congr 2; exact Fin.ext (by dsimp only; omega))
      rw [hsub, Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : v₁ ≤ t.1
      · exact (if_pos ht).symm
      · rw [if_neg ht, btFL_apply, dif_neg (show ¬ sL.2.length < n by omega),
          dif_neg (show ¬ sL.2.length - n ≤ t.1 by omega), zero_mul]
  exact ⟨fun sR hsR hR => (hex_αR sR hsR hR).choose,
    fun sL hsL hL => (hex_αL sL hsL hL).choose, fun x => funext fun q => by
      have hψx : ψ x q = ∑ p, x p * M p q := by
        have hx : x = ∑ p, x p • Pi.single p (1 : K) := by ext p; simp [Pi.single_apply]
        conv_lhs => rw [hx]
        simp [map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply, M]
      have hsum : (∑ p, x p * MR p q) + (∑ p, x p * ML p q) = ψ x q := by
        rw [hψx, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [MR, ML]; by_cases h : useR p q <;> simp [h]
      have hvR : (match hR : btRightUp T s with
          | none => (0 : btStrSpace K s)
          | some sR => (hex_αR sR (btValid_rightUp T hs hR) hR).choose
              (btFR K T hs (btValid_rightUp T hs hR) hR x)) q = ∑ p, x p * MR p q :=
        (show ∀ (o : Option (BTStr T)) (ho : btRightUp T s = o),
            (match hR : o with
              | none => (0 : btStrSpace K s)
              | some sR => (hex_αR sR (btValid_rightUp T hs (ho.trans hR)) (ho.trans hR)).choose
                  (btFR K T hs (btValid_rightUp T hs (ho.trans hR)) (ho.trans hR) x)) q =
              ∑ p, x p * MR p q from fun o ho => by
          cases o with
          | none =>
            simp only [Pi.zero_apply]; symm; refine Finset.sum_eq_zero fun p _ => ?_
            have hu : ¬ useR p q := by dsimp [useR]; rw [ho]; exact False.elim
            dsimp only [MR]; rw [if_neg hu, mul_zero]
          | some sR => exact (hex_αR sR (btValid_rightUp T hs ho) ho).choose_spec x q)
          (btRightUp T s) rfl
      have hvL : ∀ (dec : ∀ sL, Decidable (btValid T sL)),
          (match hL : btLeftDown T s with
            | none => (0 : btStrSpace K s)
            | some sL => @dite _ (btValid T sL) (dec sL)
                (fun hsL => (hex_αL sL hsL hL).choose (btFL K T hs hsL hL x)) (fun _ => 0)) q =
            ∑ p, x p * ML p q := fun dec =>
        (show ∀ (o : Option (BTStr T)) (ho : btLeftDown T s = o),
            (match hL : o with
              | none => (0 : btStrSpace K s)
              | some sL => @dite _ (btValid T sL) (dec sL)
                  (fun hsL => (hex_αL sL hsL (ho.trans hL)).choose
                    (btFL K T hs hsL (ho.trans hL) x)) (fun _ => 0)) q =
              ∑ p, x p * ML p q from fun o ho => by
          cases o with
          | none =>
            simp only [Pi.zero_apply]; dsimp only [btLeftDown] at ho
            have hmx : kf + 1 = T.valency s.1.fst := Classical.byContradiction fun h => by
              rw [if_neg h] at ho; cases ho
            rw [if_pos hmx] at ho
            have hkn : kf = n := Classical.byContradiction fun h => by rw [if_neg h] at ho; cases ho
            symm; exact Finset.sum_eq_zero fun p _ => by rw [hML_kf hmx p q (by omega), mul_zero]
          | some sL =>
            have hsL := btValid_leftDown T hs ho
            dsimp only; rw [@dif_pos (btValid T sL) (dec sL) hsL]
            exact (hex_αL sL hsL ho).choose_spec x q)
          (btLeftDown T s) rfl
      exact (Pi.add_apply _ _ q).trans ((congrArg₂ (· + ·) hvR (hvL _)).trans hsum)⟩

/-- Canonical peak decomposition of a string `bs : List Bool` into maximal blocks
`true^a ++ false^b` (`k ≥ 1`, with `b ≥ 1` on all non-final blocks and `a ≥ 1` on all non-initial
blocks). -/
def btPeaks : List Bool → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | true :: bs =>
      match btPeaks bs with
      | [] => [(1, 0)]
      | (a, b) :: ps => (a + 1, b) :: ps
  | false :: bs =>
      match btPeaks bs with
      | [] => [(0, 1)]
      | (0, b) :: ps => (0, b + 1) :: ps
      | (a + 1, b) :: ps => (0, 1) :: (a + 1, b) :: ps

private def btUnpeaks : List (ℕ × ℕ) → List Bool
  | [] => []
  | (a, b) :: ps => List.replicate a true ++ List.replicate b false ++ btUnpeaks ps

/-- Cumulative run-length offset up to the `r`-th peak of a decomposed string. -/
def btPkOff (ps : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ((ps.take r).map fun p => p.1 + p.2).sum

private lemma btPeaks_spec (bs : List Bool) :
    let ps := btPeaks bs
    0 < ps.length ∧ btUnpeaks ps = bs ∧
    (∀ r (hr : r + 1 < ps.length), 1 ≤ (ps[r]'(by omega)).2) ∧
    (∀ r (hr : r < ps.length), 0 < r → 1 ≤ (ps[r]'hr).1) ∧
    btPkOff ps ps.length = bs.length ∧
    (∀ r (hr : r < ps.length),
      btPkOff ps (r + 1) = btPkOff ps r + (ps[r]'hr).1 + (ps[r]'hr).2 ∧
      (∀ t < (ps[r]'hr).1, ∃ hlt : btPkOff ps r + t < bs.length,
        bs[btPkOff ps r + t]'hlt = true) ∧
      (∀ t < (ps[r]'hr).2, ∃ hlt : btPkOff ps r + (ps[r]'hr).1 + t < bs.length,
        bs[btPkOff ps r + (ps[r]'hr).1 + t]'hlt = false)) := by
  have h1234 : ∀ l : List Bool,
      0 < (btPeaks l).length ∧ btUnpeaks (btPeaks l) = l ∧
      (∀ r (hr : r + 1 < (btPeaks l).length), 1 ≤ ((btPeaks l)[r]'(by omega)).2) ∧
      (∀ r (hr : r < (btPeaks l).length), 0 < r → 1 ≤ ((btPeaks l)[r]'hr).1) := by
    intro l; induction l with
    | nil => simp [btPeaks, btUnpeaks]
    | cons c cs ih =>
      rcases ih with ⟨hp, hu, hb, ha⟩
      have hsplit : ∀ (q : List (ℕ × ℕ)),
          0 < q.length → btUnpeaks q = cs →
          (∀ r (hr : r + 1 < q.length), 1 ≤ (q[r]'(Nat.lt_of_succ_lt hr)).2) →
          (∀ r (hr : r < q.length), 0 < r → 1 ≤ (q[r]'hr).1) →
          let q' : List (ℕ × ℕ) := match c with
            | false => match q with
              | [] => [(0, 1)]
              | (0, b) :: tl => (0, b + 1) :: tl
              | (a + 1, b) :: tl => (0, 1) :: (a + 1, b) :: tl
            | true => match q with
              | [] => [(1, 0)]
              | (a, b) :: tl => (a + 1, b) :: tl
          0 < q'.length ∧ btUnpeaks q' = c :: cs ∧
          (∀ r (hr : r + 1 < q'.length), 1 ≤ (q'[r]'(Nat.lt_of_succ_lt hr)).2) ∧
          (∀ r (hr : r < q'.length), 0 < r → 1 ≤ (q'[r]'hr).1) := by
        intro q hqp hqu hqb hqa
        rcases q with _ | ⟨⟨_ | a, b⟩, tl⟩
        · simp at hqp
        · cases c
          · exact ⟨by simp,
              by simpa [btUnpeaks, List.replicate_succ] using congrArg (false :: ·) hqu,
              fun r hr => by cases r with | zero => dsimp; omega | succ r => exact hqb (r + 1) hr,
              fun r hr hrp => by
                cases r with | zero => omega | succ r => exact hqa (r + 1) hr hrp⟩
          · exact ⟨by simp,
              by simpa [btUnpeaks, List.replicate_succ] using congrArg (true :: ·) hqu,
              fun r hr => by
                cases r with | zero => exact hqb 0 hr | succ r => exact hqb (r + 1) hr,
              fun r hr hrp => by
                cases r with | zero => omega | succ r => exact hqa (r + 1) hr hrp⟩
        · cases c
          · exact ⟨by simp,
              by simpa [btUnpeaks, List.replicate_succ] using congrArg (false :: ·) hqu,
              fun r hr => by
                cases r with | zero => simp | succ r => exact hqb r (by simpa using hr),
              fun r hr hrp => by
                rcases r with _ | _ | r
                · omega
                · dsimp; omega
                · exact hqa (r + 1) (by simpa using hr) (Nat.succ_pos _)⟩
          · exact ⟨by simp,
              by simpa [btUnpeaks, List.replicate_succ] using congrArg (true :: ·) hqu,
              fun r hr => by
                cases r with | zero => exact hqb 0 hr | succ r => exact hqb (r + 1) hr,
              fun r hr hrp => by
                cases r with | zero => omega | succ r => exact hqa (r + 1) hr hrp⟩
      cases c <;> exact hsplit (btPeaks cs) hp hu hb ha
  rcases h1234 bs with ⟨hp, hu, hb, ha⟩
  have hlen : ∀ l, (btUnpeaks l).length = (l.map fun p => p.1 + p.2).sum := by
    intro l; induction l with | nil => rfl | cons p tl ih => simp [btUnpeaks, ih, add_assoc]
  have hget : ∀ (l : List (ℕ × ℕ)) r (hr : r < l.length),
      (∀ t < (l[r]'hr).1, ∃ hlt, (btUnpeaks l)[btPkOff l r + t]'hlt = true) ∧
      (∀ t < (l[r]'hr).2,
        ∃ hlt, (btUnpeaks l)[btPkOff l r + (l[r]'hr).1 + t]'hlt = false) := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons p tl ih =>
      intro r hr; rcases p with ⟨a, b⟩
      cases r with
      | zero =>
        simp only [btPkOff, List.take_zero, List.map_nil, List.sum_nil, zero_add,
          List.getElem_cons_zero, btUnpeaks, List.append_assoc]
        exact ⟨fun t ht => ⟨by simp; omega, by
            rw [List.getElem_append_left (by simp only [List.length_replicate]; exact ht)]
            simp⟩,
          fun t ht => ⟨by simp; omega, by
            rw [List.getElem_append_right (by simp),
              List.getElem_append_left (by simp; omega)]; simp⟩⟩
      | succ r =>
        have hro : btPkOff ((a, b) :: tl) (r + 1) = a + b + btPkOff tl r := by
          simp [btPkOff, add_assoc]
        rcases ih r (Nat.lt_of_succ_lt_succ hr) with ⟨i1, i2⟩
        refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · rcases i1 t ht with ⟨hlt, he⟩
          refine ⟨by simp [btUnpeaks, hro]; omega, ?_⟩
          simp only [btUnpeaks, hro]; rw [List.getElem_append_right (by simp; omega)]
          convert he using 2; simp; omega
        · rcases i2 t ht with ⟨hlt, he⟩
          refine ⟨by simp [btUnpeaks, hro]; omega, ?_⟩
          simp only [btUnpeaks, hro]; rw [List.getElem_append_right (by simp; omega)]
          convert he using 2; simp; omega
  refine ⟨hp, hu, hb, ha, by dsimp [btPkOff]; rw [List.take_of_length_le le_rfl, ← hlen, hu],
    fun r hr => ⟨by
        have htk : (btPeaks bs).take (r + 1) = (btPeaks bs).take r ++ [(btPeaks bs)[r]'hr] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hr]; simp
        dsimp only [btPkOff]; rw [htk]; simp only [List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, add_assoc],
      fun t ht => by
        rcases (hget (btPeaks bs) r hr).1 t ht with ⟨hl, e⟩
        exact ⟨by rwa [hu] at hl, (getElem_congr_coll hu.symm).trans e⟩,
      fun t ht => by
        rcases (hget (btPeaks bs) r hr).2 t ht with ⟨hl, e⟩
        exact ⟨by rwa [hu] at hl, (getElem_congr_coll hu.symm).trans e⟩⟩⟩

/-- Explicit Heller syzygy string `Ω(s)` of any valid Brauer tree string `s`. -/
def btOmega (T : BrauerTree) (s : BTStr T) : BTStr T :=
  let ds := btDarts T s.1 s.2
  let ps := btPeaks s.2
  let k := ps.length
  (btStep T (ds s.2.length) false,
    (List.finRange k).flatMap fun m =>
      let r := k - 1 - m.1
      let ab := ps[r]'(by omega)
      let dr := ds (btPkOff ps r + ab.1)
      let fm := if m.1 = 0 then T.valency dr.fst - 1 - ab.2 else T.valency dr.fst - ab.2
      let tm := if r = 0 then T.valency dr.snd - 1 - ab.1 else T.valency dr.snd - ab.1
      List.replicate fm false ++ List.replicate tm true)

/-- Dimension-counting exactness helper for a finite-dimensional sequence `0 → U → Q → V → 0`. -/
private lemma btAlt_cancel (K : Type u) [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    {k : ℕ} (omOff : ℕ → ℕ) (fm tm : Fin k → ℕ)
    (hstep : ∀ m : Fin k, omOff (m.1 + 1) = omOff m.1 + fm m + tm m)
    (hstr : ∀ a b : Fin k, a.1 < b.1 → 0 < b.1 → omOff a.1 < omOff b.1)
    (htpos : ∀ m : Fin k, m.1 + 1 < k → 1 ≤ tm m)
    (vA vB : Fin k → V)
    (hmatch : ∀ (m : Fin k), 0 < m.1 →
      vA m = vB ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩)
    (u : ℕ) :
    (∑ m : Fin k, (-1 : K) ^ m.1 •
      (if 0 < m.1 ∧ u = omOff m.1 then vA m
       else if m.1 + 1 < k ∧ u = omOff m.1 + fm m + tm m then vB m
       else 0)) = 0 := by
  by_cases hglue : ∃ m : Fin k, 0 < m.1 ∧ u = omOff m.1
  · rcases hglue with ⟨m, hmp, hue⟩
    let mp : Fin k := ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
    have hne : mp ≠ m := fun h => by have := congrArg Fin.val h; dsimp [mp] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mp),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m⟩),
      Finset.sum_eq_zero fun t ht => by
        have h1 : t ≠ m := (Finset.mem_erase.mp ht).1
        have h2 : t ≠ mp := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        rw [if_neg (by
            rintro ⟨htp, hte⟩; apply h1; apply Fin.ext; by_contra htm
            rcases lt_or_gt_of_ne htm with hl | hg
            · have := hstr t m hl hmp; omega
            · have := hstr m t hg htp; omega),
          if_neg (by
            rintro ⟨htk, hte⟩; apply h2; apply Fin.ext; dsimp only [mp]
            rw [← hstep t] at hte; let t1 : Fin k := ⟨t.1 + 1, htk⟩
            by_contra htm
            rcases lt_or_gt_of_ne (show t1.1 ≠ m.1 by dsimp [t1]; omega) with hl | hg
            · have := hstr t1 m hl hmp; dsimp [t1] at this; omega
            · have := hstr m t1 hg (Nat.succ_pos _); dsimp [t1] at this; omega),
          smul_zero], add_zero]
    have hmp2 : mp.1 + 1 < k ∧ u = omOff mp.1 + fm mp + tm mp :=
      ⟨by have := m.2; dsimp [mp]; omega, by
        rw [← hstep mp, show mp.1 + 1 = m.1 by dsimp [mp]; omega]; exact hue⟩
    have hpow : (-1 : K) ^ m.1 = -((-1 : K) ^ mp.1) := by
      rw [show m.1 = mp.1 + 1 from (Nat.sub_add_cancel hmp).symm, pow_succ, mul_neg_one]
    rw [if_neg (fun ⟨_, he⟩ => by have := htpos mp hmp2.1; omega),
      if_pos hmp2, if_pos ⟨hmp, hue⟩, hmatch m hmp, hpow, neg_smul, add_neg_cancel]
  · exact Finset.sum_eq_zero fun m _ => by
      rw [if_neg fun h => hglue ⟨m, h⟩, if_neg fun ⟨hmk, he⟩ =>
        hglue ⟨⟨m.1 + 1, hmk⟩, Nat.succ_pos _, (hstep m).symm ▸ he⟩, smul_zero]

private lemma btExact_of_finrank (K A : Type u) [Field K] [Ring A] [Algebra K A]
    {U Q V : Type u} [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
    [AddCommGroup Q] [Module K Q] [Module A Q] [IsScalarTower K A Q]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K U] [FiniteDimensional K Q] [FiniteDimensional K V]
    (ι : U →ₗ[A] Q) (π : Q →ₗ[A] V)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (h0 : ∀ x, π (ι x) = 0)
    (hdim : Module.finrank K V + Module.finrank K U = Module.finrank K Q) :
    LinearMap.ker π = LinearMap.range ι := by
  let ιK := ι.restrictScalars K; let πK := π.restrictScalars K
  have hke : LinearMap.ker πK = LinearMap.range ιK := by
    refine (Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨x, rfl⟩; exact h0 x) ?_).symm
    have h1 := LinearMap.finrank_range_add_finrank_ker πK
    rw [show LinearMap.range πK = ⊤ from LinearMap.range_eq_top.mpr hπ, finrank_top] at h1
    rw [show Module.finrank K (LinearMap.range ιK) = Module.finrank K U from
      LinearMap.finrank_range_of_inj hι]; omega
  exact Submodule.ext fun y => SetLike.ext_iff.mp hke y

private lemma btOmega_pVec_coord (K : Type u) [Field K] (T : BrauerTree) {nΩ : ℕ}
    (x : Fin (nΩ + 1) → K) (u : Fin (nΩ + 1)) (lo fm tm c0 : ℕ) (j : Fin T.numEdges)
    (d : T.tree.Dart) (hlo : lo ≤ u.1) (hhi : u.1 ≤ lo + fm + tm)
    (hc0_pos : 1 ≤ c0) (hc0_sum : c0 + fm = T.valency d.fst) (htm_lt : tm < T.valency d.snd)
    (pv : Fin (nΩ + 1) → BrauerTreeAlgebra K T)
    (hpv : ∀ q : Fin (nΩ + 1), pv q =
      if q.1 < lo then 0
      else if q.1 < lo + fm then btCyc K T (c0 + (q.1 - lo)) ((btPrev T)^[c0 + (q.1 - lo)] d)
      else if q.1 = lo + fm then btSoc K T j
      else if q.1 ≤ lo + fm + tm then
        btCyc K T (T.valency d.snd - (q.1 - (lo + fm)))
          ((btPrev T)^[T.valency d.snd - (q.1 - (lo + fm))] d.symm)
      else 0)
    (hsum : (∑ q, x q • pv q) = 0) : x u = 0 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hpfst : ∀ c (y : T.tree.Dart), ((btPrev T)^[c] y).fst = y.fst := fun c => by
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro y; rw [Function.iterate_succ_apply']
      exact (congrArg (fun z : T.tree.Dart => z.fst) (btNext_prev T _)).trans (ih y)
  let B := btBasis K T
  have hBb : ∀ b, btBVec K T b = B b := fun b => (btBasis_apply K T b).symm
  let bOfQ (w : Fin (nΩ + 1)) (_ : lo ≤ w.1) (_ : w.1 ≤ lo + fm + tm) : BTIdx T :=
    if hw1 : w.1 < lo + fm then
      let c := c0 + (w.1 - lo)
      Sum.inr (Sum.inl ⟨(btPrev T)^[c] d, ⟨c - 1, by rw [hpfst]; dsimp only [c]; omega⟩⟩)
    else if hw2 : w.1 = lo + fm then Sum.inr (Sum.inr j)
    else
      let c := T.valency d.snd - (w.1 - (lo + fm))
      Sum.inr (Sum.inl ⟨(btPrev T)^[c] d.symm, ⟨c - 1, by
        rw [hpfst]; dsimp only [c]; change _ < T.valency d.snd - 1; omega⟩⟩)
  have hpb : ∀ w w1 w2, pv w = B (bOfQ w w1 w2) := fun w w1 w2 => by
    rw [hpv w, if_neg (by omega)]; dsimp only [bOfQ]
    by_cases g2 : w.1 < lo + fm
    · rw [if_pos g2, dif_pos g2, ← hBb]; dsimp [btBVec]
      rw [show c0 + (w.1 - lo) - 1 + 1 = c0 + (w.1 - lo) by omega]
    · rw [if_neg g2, dif_neg g2]; by_cases g3 : w.1 = lo + fm
      · rw [if_pos g3, dif_pos g3, ← hBb]; rfl
      · rw [if_neg g3, dif_neg g3, if_pos w2, ← hBb]; dsimp [btBVec]
        rw [show T.valency d.snd - (w.1 - (lo + fm)) - 1 + 1 =
          T.valency d.snd - (w.1 - (lo + fm)) by omega]
  have hc := congrArg (fun z => B.repr z (bOfQ u hlo hhi)) hsum
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.zero_apply] at hc
  rw [Finset.sum_eq_single u (fun q _ hqu => by
    by_cases hq : lo ≤ q.1 ∧ q.1 ≤ lo + fm + tm
    · rw [hpb q hq.1 hq.2, Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun he => hqu
        (Fin.ext (by
          dsimp only [bOfQ] at he; split_ifs at he
          · have := congrArg (fun p : Σ y : T.tree.Dart, Fin (T.valency y.fst - 1) => p.2.1)
              (Sum.inl.inj (Sum.inr.inj he)); dsimp at this; omega
          · cases he
          · have := congrArg (fun p : Σ y : T.tree.Dart, Fin (T.valency y.fst - 1) => p.1.fst)
              (Sum.inl.inj (Sum.inr.inj he)); dsimp at this; rw [hpfst, hpfst] at this
            exact absurd this d.adj.ne
          · cases he
          · omega
          · cases he
          · have := congrArg (fun p : Σ y : T.tree.Dart, Fin (T.valency y.fst - 1) => p.1.fst)
              (Sum.inl.inj (Sum.inr.inj he)); dsimp at this; rw [hpfst, hpfst] at this
            exact absurd this.symm d.adj.ne
          · cases he
          · have := congrArg (fun p : Σ y : T.tree.Dart, Fin (T.valency y.fst - 1) => p.2.1)
              (Sum.inl.inj (Sum.inr.inj he)); dsimp at this; omega))),
        mul_zero]
    · rw [hpv q]; split_ifs <;> first | omega | simp) (by simp),
    hpb u hlo hhi, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hc
  exact hc

private lemma btOmega_dim_eq {k n nΩ : ℕ} (hk_pos : 0 < k)
    (aOf bOf v0 v1 : Fin k → ℕ) (ha_lt : ∀ r, aOf r < v1 r) (hb_lt : ∀ r, bOf r < v0 r)
    (hn_sum : n = ∑ r : Fin k, (aOf r + bOf r))
    (hnΩ_sum : nΩ = ∑ m : Fin k,
      let r : Fin k :=
        ⟨k - 1 - m.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk_pos Nat.one_pos)⟩
      ((if m.1 = 0 then v0 r - 1 - bOf r else v0 r - bOf r) +
        (if r.1 = 0 then v1 r - 1 - aOf r else v1 r - aOf r))) :
    (n + 1) + (nΩ + 1) = ∑ r : Fin k, (v0 r + v1 r) := by
  let rOf (m : Fin k) : Fin k := ⟨k - 1 - m.1, by omega⟩
  let mOf (r : Fin k) : Fin k := ⟨k - 1 - r.1, by omega⟩
  have hre : nΩ = ∑ r : Fin k,
      ((if r.1 = k - 1 then v0 r - 1 - bOf r else v0 r - bOf r) +
        (if r.1 = 0 then v1 r - 1 - aOf r else v1 r - aOf r)) :=
    hnΩ_sum.trans (Finset.sum_bij (fun m _ => rOf m) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [rOf] at this; omega))
      (fun r _ => ⟨mOf r, Finset.mem_univ _, Fin.ext (by dsimp [rOf, mOf]; omega)⟩)
      (fun m _ => by
        dsimp only [rOf]; congr 1
        by_cases h0 : m.1 = 0
        · rw [if_pos h0, if_pos (by omega)]
        · rw [if_neg h0, if_neg (by omega)]))
  have h1 : (1 : ℕ) = ∑ r : Fin k, if r.1 = k - 1 then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩
      (fun r _ hr => if_neg fun h => hr (Fin.ext h)) (by simp)]; simp
  have h2 : (1 : ℕ) = ∑ r : Fin k, if r.1 = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨0, hk_pos⟩
      (fun r _ hr => if_neg fun h => hr (Fin.ext h)) (by simp)]; simp
  have htot : (∑ r : Fin k, (aOf r + bOf r)) +
      (∑ r : Fin k, ((if r.1 = k - 1 then v0 r - 1 - bOf r else v0 r - bOf r) +
        (if r.1 = 0 then v1 r - 1 - aOf r else v1 r - aOf r))) + 1 + 1 =
      ∑ r : Fin k, (v0 r + v1 r) := by
    conv_lhs => rhs; rw [h2]
    conv_lhs => lhs; rhs; rw [h1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by have := ha_lt r; have := hb_lt r; split_ifs <;> omega
  rw [hn_sum, hre]; omega

/-- Exact minimal projective presentation `0 → M(btOmega T s) → ⨁_r P_{j_r} → M(s) → 0` of every
valid string module `M(s)`, with `btValid T (btOmega T s)`. -/
private lemma btOmega_pi_iota_zero (K : Type u) [Field K] {n k nΩ : ℕ}
    (rOf mOf : Fin k → Fin k) (hrm : ∀ r, rOf (mOf r) = r)
    (hmr : ∀ m, mOf (rOf m) = m)
    (aOf bOf topOf fm tm : Fin k → ℕ) (omOff : ℕ → ℕ)
    (htop_le : ∀ r, topOf r + bOf r ≤ n)
    (hstep_top : ∀ (m : Fin k), 0 < m.1 →
      let mp : Fin k := ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
      topOf (rOf mp) - aOf (rOf mp) = topOf (rOf m) + bOf (rOf m))
    (hom_step : ∀ m : Fin k, omOff (m.1 + 1) = omOff m.1 + fm m + tm m)
    (hom_mono : ∀ a b, a ≤ b → omOff a ≤ omOff b)
    (htm_pos : ∀ m : Fin k, m.1 + 1 < k → 0 < tm m)
    (pv : Fin k → Fin (nΩ + 1) → (Fin (n + 1) → K))
    (hpv : ∀ (m : Fin k) (u : Fin (nΩ + 1)),
      pv m u =
        if 0 < m.1 ∧ u.1 = omOff m.1 then
          Pi.single ⟨topOf (rOf m) + bOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
        else if m.1 + 1 < k ∧ u.1 = omOff m.1 + fm m + tm m then
          Pi.single ⟨topOf (rOf m) - aOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
        else 0)
    (u : Fin (nΩ + 1)) :
    (∑ r : Fin k, (-1 : K) ^ (mOf r).1 • pv (mOf r) u) = 0 := by
  have hre : (∑ r : Fin k, (-1 : K) ^ (mOf r).1 • pv (mOf r) u) =
      ∑ m : Fin k, (-1 : K) ^ m.1 • pv m u :=
    Finset.sum_bij (fun r _ => mOf r) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by have := congrArg rOf h; rwa [hrm, hrm] at this)
      (fun m _ => ⟨rOf m, Finset.mem_univ _, hmr m⟩)
      (fun _ _ => rfl)
  rw [hre]; simp_rw [hpv]
  exact btAlt_cancel K omOff fm tm hom_step
    (fun a b hab _ => by
      have ha : a.1 < k := a.2; have hb : b.1 < k := b.2
      have h1 : omOff (a.1 + 1) ≤ omOff b.1 := hom_mono (a.1 + 1) b.1 hab
      have h2 : omOff (a.1 + 1) = omOff a.1 + fm a + tm a := hom_step a
      have h3 : 0 < tm a := htm_pos a (by omega)
      omega)
    htm_pos
    (fun m => Pi.single ⟨topOf (rOf m) + bOf (rOf m),
      Nat.lt_succ_of_le (htop_le (rOf m))⟩ 1)
    (fun m => Pi.single ⟨topOf (rOf m) - aOf (rOf m),
      Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (le_trans (Nat.le_add_right _ _)
        (htop_le (rOf m))))⟩ 1)
    (fun m hmp => congrArg (fun idx => Pi.single idx (1 : K))
      (Fin.ext (hstep_top m hmp).symm))
    u.1

private lemma btPi_linear_eq_zero (K : Type u) [Field K] {W : Type u}
    [AddCommGroup W] [Module K W] {n : ℕ} (f : (Fin n → K) →ₗ[K] W)
    (h : ∀ u : Fin n, f (Pi.single u 1) = 0) (x : Fin n → K) : f x = 0 := by
  have hx : x = ∑ u : Fin n, x u • Pi.single u (1 : K) := funext fun u => by
    rw [Finset.sum_apply, Finset.sum_eq_single u
      (fun q _ hq => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hq), smul_zero])
      (fun hn => absurd (Finset.mem_univ u) hn),
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun u _ => by rw [map_smul, h u, smul_zero]

private lemma btOmega_pi_surj (K : Type u) [Field K] (T : BrauerTree)
    (s : BTStr T) (hs : btValid T s) {k : ℕ} (hk_pos : 0 < k)
    (off : ℕ → ℕ) (h_tot : off k = s.2.length) (h_zero : off 0 = 0)
    (h_le : ∀ m ≤ k, off m ≤ s.2.length)
    (aOf bOf : Fin k → ℕ)
    (h_blk : ∀ r : Fin k, off (r.1 + 1) = off r.1 + aOf r + bOf r)
    (jOf : Fin k → Fin T.numEdges) (dOf : Fin k → T.tree.Dart)
    (htop_le : ∀ r : Fin k, off r.1 + aOf r + bOf r ≤ s.2.length)
    (hmem_s1 : ∀ (r : Fin k) (c : ℕ),
      btCyc K T c ((btPrev T)^[c] (dOf r).symm) ∈
        leftProjIdeal (BrauerTreeAlgebra K T) (btE K T (jOf r)))
    (hmem_s0 : ∀ (r : Fin k) (c : ℕ),
      btCyc K T c ((btPrev T)^[c] (dOf r)) ∈
        leftProjIdeal (BrauerTreeAlgebra K T) (btE K T (jOf r)))
    (hcyc_s0 : let _ := btStrModInst K T s hs
      ∀ (r : Fin k) (c : ℕ),
        btCyc K T c ((btPrev T)^[c] (dOf r)) •
          (Pi.single (⟨off r.1 + aOf r, Nat.lt_succ_of_le
            (le_trans (Nat.le_add_right _ _) (htop_le r))⟩ :
            Fin (s.2.length + 1)) (1 : K) : btStrSpace K s) =
        if hc : c ≤ bOf r then
          Pi.single ⟨off r.1 + aOf r + c, by have := htop_le r; omega⟩ 1
        else 0)
    (hcyc_s1 : let _ := btStrModInst K T s hs
      ∀ (r : Fin k) (c : ℕ),
        btCyc K T c ((btPrev T)^[c] (dOf r).symm) •
          (Pi.single (⟨off r.1 + aOf r, Nat.lt_succ_of_le
            (le_trans (Nat.le_add_right _ _) (htop_le r))⟩ :
            Fin (s.2.length + 1)) (1 : K) : btStrSpace K s) =
        if hc : c ≤ aOf r then
          Pi.single ⟨off r.1 + aOf r - c, by have := htop_le r; omega⟩ 1
        else 0)
    (π : (∀ r : Fin k, btProj K T (jOf r)) →ₗ[K] btStrSpace K s)
    (hπ1 : let _ := btStrModInst K T s hs
      ∀ (r : Fin k) (z : btProj K T (jOf r)),
        π (Pi.single r z) = z.1 • (Pi.single (⟨off r.1 + aOf r,
          Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) (htop_le r))⟩ :
          Fin (s.2.length + 1)) (1 : K) : btStrSpace K s)) :
    Function.Surjective π := fun w => by
  let _ := btStrModInst K T s hs
  have hbas : ∀ q : Fin (s.2.length + 1), ∃ y, π y = Pi.single q 1 := fun q => by
    have hfind : ∃ r : Fin k, off r.1 ≤ q.1 ∧ q.1 ≤ off (r.1 + 1) := by
      have hq2 : q.1 < s.2.length + 1 := q.2
      by_cases hqn : q.1 = s.2.length
      · exact ⟨⟨k - 1, by omega⟩,
          le_trans (h_le (k - 1) (Nat.sub_le k 1)) (le_of_eq hqn.symm),
          by dsimp only; rw [Nat.sub_add_cancel hk_pos, h_tot, hqn]⟩
      · have : ∀ r ≤ k, q.1 < off r →
            ∃ i : Fin k, off i.1 ≤ q.1 ∧ q.1 ≤ off (i.1 + 1) := by
          intro r; induction r with
          | zero => intro _ h; rw [h_zero] at h; exact absurd h (Nat.not_lt_zero _)
          | succ r ih =>
            intro hr hlt; by_cases hge : off r ≤ q.1
            · exact ⟨⟨r, hr⟩, hge, le_of_lt hlt⟩
            · exact ih (by omega) (by omega)
        exact this k le_rfl (by rw [h_tot]; omega)
    rcases hfind with ⟨r, hlo, hhi⟩
    have hhi' : q.1 ≤ off r.1 + aOf r + bOf r := (h_blk r) ▸ hhi
    by_cases hle : q.1 ≤ off r.1 + aOf r
    · let c := off r.1 + aOf r - q.1
      refine ⟨Pi.single r ⟨btCyc K T c ((btPrev T)^[c] (dOf r).symm), hmem_s1 r c⟩, ?_⟩
      rw [hπ1, hcyc_s1, dif_pos (by dsimp only [c]; omega)]
      exact congrArg (fun idx => (Pi.single idx (1 : K) : btStrSpace K s))
        (Fin.ext (by dsimp only [c]; omega))
    · let c := q.1 - (off r.1 + aOf r)
      refine ⟨Pi.single r ⟨btCyc K T c ((btPrev T)^[c] (dOf r)), hmem_s0 r c⟩, ?_⟩
      rw [hπ1, hcyc_s0, dif_pos (by dsimp only [c]; omega)]
      exact congrArg (fun idx => (Pi.single idx (1 : K) : btStrSpace K s))
        (Fin.ext (by dsimp only [c]; omega))
  choose yq hyq using hbas
  refine ⟨∑ q, w q • yq q, ?_⟩
  rw [map_sum]
  refine funext fun u => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single u
    (fun q _ hq => by
      rw [map_smul, hyq, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hq), smul_zero])
    (fun hn => absurd (Finset.mem_univ u) hn),
    map_smul, hyq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

private lemma btOmega_pVec_smul_top (K : Type u) [Field K] (T : BrauerTree)
    (s : BTStr T) (hs : btValid T s) {k nΩ : ℕ}
    (rOf : Fin k → Fin k) (jOf : Fin k → Fin T.numEdges) (dOf : Fin k → T.tree.Dart)
    (aOf bOf topOf fm tm c0Of : Fin k → ℕ) (omOff : ℕ → ℕ)
    (htop_le : ∀ r : Fin k, aOf r ≤ topOf r ∧ topOf r + bOf r ≤ s.2.length)
    (ha_lt : ∀ r : Fin k, aOf r < T.valency (dOf r).snd)
    (hb_lt : ∀ r : Fin k, bOf r < T.valency (dOf r).fst)
    (hfm_pos : ∀ m : Fin k, 0 < m.1 → 1 ≤ fm m)
    (htm_pos : ∀ m : Fin k, m.1 + 1 < k → 1 ≤ tm m)
    (htm_def : ∀ m : Fin k, tm m = if k - 1 - m.1 = 0 then
      T.valency (dOf (rOf m)).snd - 1 - aOf (rOf m)
      else T.valency (dOf (rOf m)).snd - aOf (rOf m))
    (hc0_def : ∀ m : Fin k, c0Of m = if m.1 = 0 then bOf (rOf m) + 1 else bOf (rOf m))
    (hsoc_eq : ∀ r : Fin k, btSoc K T (jOf r) =
      btCyc K T (T.valency (dOf r).fst) ((btPrev T)^[T.valency (dOf r).fst] (dOf r)))
    (hcyc_s0 : let _ := btStrModInst K T s hs
      ∀ (r : Fin k) (c : ℕ),
        btCyc K T c ((btPrev T)^[c] (dOf r)) •
          (Pi.single (⟨topOf r, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _)
            (htop_le r).2)⟩ : Fin (s.2.length + 1)) (1 : K) : btStrSpace K s) =
        if hc : c ≤ bOf r then
          Pi.single ⟨topOf r + c, by have := htop_le r; omega⟩ 1
        else 0)
    (hcyc_s1 : let _ := btStrModInst K T s hs
      ∀ (r : Fin k) (c : ℕ),
        btCyc K T c ((btPrev T)^[c] (dOf r).symm) •
          (Pi.single (⟨topOf r, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _)
            (htop_le r).2)⟩ : Fin (s.2.length + 1)) (1 : K) : btStrSpace K s) =
        if hc : c ≤ aOf r then
          Pi.single ⟨topOf r - c, by have := htop_le r; omega⟩ 1
        else 0)
    (pVec : Fin k → Fin (nΩ + 1) → BrauerTreeAlgebra K T)
    (hpVec_def : ∀ (m : Fin k) (u : Fin (nΩ + 1)), pVec m u =
      if u.1 < omOff m.1 then 0
      else if u.1 < omOff m.1 + fm m then
        btCyc K T (c0Of m + (u.1 - omOff m.1))
          ((btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf (rOf m)))
      else if u.1 = omOff m.1 + fm m then btSoc K T (jOf (rOf m))
      else if u.1 ≤ omOff m.1 + fm m + tm m then
        btCyc K T (T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m)))
          ((btPrev T)^[T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m))]
            (dOf (rOf m)).symm)
      else 0)
    (u : Fin (nΩ + 1)) (m : Fin k) :
    let _ := btStrModInst K T s hs
    pVec m u • (Pi.single (⟨topOf (rOf m), Nat.lt_succ_of_le
      (le_trans (Nat.le_add_right _ _) (htop_le (rOf m)).2)⟩ :
      Fin (s.2.length + 1)) (1 : K) : btStrSpace K s) =
      if 0 < m.1 ∧ u.1 = omOff m.1 then
        Pi.single ⟨topOf (rOf m) + bOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
      else if m.1 + 1 < k ∧ u.1 = omOff m.1 + fm m + tm m then
        Pi.single ⟨topOf (rOf m) - aOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
      else 0 := by
  let _ := btStrModInst K T s hs
  intro _
  have hm_lt : m.1 < k := m.2
  rw [hpVec_def]
  by_cases g1 : u.1 < omOff m.1
  · rw [if_pos g1, zero_smul, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg g1]; by_cases g2 : u.1 < omOff m.1 + fm m
    · rw [if_pos g2, hcyc_s0]
      by_cases h1 : 0 < m.1 ∧ u.1 = omOff m.1
      · rw [if_pos h1, dif_pos (by rw [hc0_def, if_neg (by omega)]; omega)]
        congr 1; exact Fin.ext (by dsimp only; rw [hc0_def, if_neg (by omega)]; omega)
      · rw [if_neg h1, dif_neg (by rw [hc0_def]; split_ifs <;> omega), if_neg (by omega)]
    · rw [if_neg g2]; by_cases g3 : u.1 = omOff m.1 + fm m
      · rw [if_pos g3,
          if_neg (by rintro ⟨hp, _⟩; have := hfm_pos m hp; omega),
          if_neg (by rintro ⟨hmk, _⟩; have := htm_pos m hmk; omega),
          hsoc_eq (rOf m), hcyc_s0, dif_neg (by have := hb_lt (rOf m); omega)]
      · rw [if_neg g3]; by_cases g4 : u.1 ≤ omOff m.1 + fm m + tm m
        · have hal : aOf (rOf m) < T.valency (dOf (rOf m)).snd := ha_lt (rOf m)
          have htm_d := htm_def m
          rw [if_pos g4, if_neg (by omega), hcyc_s1]
          by_cases h2 : m.1 + 1 < k ∧ u.1 = omOff m.1 + fm m + tm m
          · rw [if_neg (by omega)] at htm_d
            have hce : T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m)) =
                aOf (rOf m) := by omega
            rw [if_pos h2, dif_pos (by omega)]
            refine congrArg (fun idx : Fin (s.2.length + 1) =>
              (Pi.single idx (1 : K) : btStrSpace K s)) (Fin.ext ?_)
            exact congrArg (topOf (rOf m) - ·) hce
          · rw [if_neg h2, dif_neg (by
              by_cases hz : k - 1 - m.1 = 0
              · rw [if_pos hz] at htm_d; omega
              · have hne : u.1 ≠ omOff m.1 + fm m + tm m := fun h => h2 ⟨by omega, h⟩
                rw [if_neg hz] at htm_d; omega)]
        · rw [if_neg g4, zero_smul, if_neg (by omega), if_neg (by omega)]

private lemma btOmega_pVec_linIndep (K : Type u) [Field K] (T : BrauerTree)
    {k nΩ : ℕ} (hk_pos : 0 < k) (rOf mOf : Fin k → Fin k)
    (hmr : ∀ m, mOf (rOf m) = m)
    (jOf : Fin k → Fin T.numEdges) (dOf : Fin k → T.tree.Dart)
    (fm tm c0Of : Fin k → ℕ) (omOff : ℕ → ℕ)
    (hom_tot : omOff k = nΩ)
    (hom_step : ∀ m : Fin k, omOff (m.1 + 1) = omOff m.1 + fm m + tm m)
    (hom_le : ∀ m ≤ k, omOff m ≤ nΩ)
    (hloc_idx : ∀ q < nΩ, ∃ m : Fin k, omOff m.1 ≤ q ∧ q < omOff (m.1 + 1))
    (hc0_pos : ∀ m : Fin k, 1 ≤ c0Of m)
    (hc0_sum : ∀ m : Fin k, c0Of m + fm m = T.valency (dOf (rOf m)).fst)
    (htm_lt : ∀ m : Fin k, tm m < T.valency (dOf (rOf m)).snd)
    (pVec : ∀ m : Fin k, Fin (nΩ + 1) → btProj K T (jOf (rOf m)))
    (hpVec_def : ∀ (m : Fin k) (u : Fin (nΩ + 1)),
      (pVec m u).1 =
        if u.1 < omOff m.1 then 0
        else if u.1 < omOff m.1 + fm m then
          btCyc K T (c0Of m + (u.1 - omOff m.1))
            ((btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf (rOf m)))
        else if u.1 = omOff m.1 + fm m then btSoc K T (jOf (rOf m))
        else if u.1 ≤ omOff m.1 + fm m + tm m then
          btCyc K T (T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m)))
            ((btPrev T)^[T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m))]
              (dOf (rOf m)).symm)
        else 0)
    (ι : (Fin (nΩ + 1) → K) → ∀ r : Fin k, btProj K T (jOf r))
    (hι0 : ∀ r, (ι 0 r).1 = 0)
    (hι_val : ∀ (x : Fin (nΩ + 1) → K) (r : Fin k),
      (ι x r).1 = (-1 : K) ^ (mOf r).1 • (∑ u, x u • (pVec (mOf r) u).1))
    (x : Fin (nΩ + 1) → K) (hx : ι x = ι 0) : x = 0 := by
  ext u
  have hblk_u : ∃ m : Fin k, omOff m.1 ≤ u.1 ∧ u.1 ≤ omOff m.1 + fm m + tm m := by
    by_cases hun : u.1 = nΩ
    · let mL : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
      refine ⟨mL, le_trans (hom_le (k - 1) (Nat.sub_le k 1)) (le_of_eq hun.symm), ?_⟩
      have hst : omOff (k - 1 + 1) = omOff mL.1 + fm mL + tm mL := hom_step mL
      rw [Nat.sub_add_cancel hk_pos, hom_tot] at hst; omega
    · have hu_lt : u.1 < nΩ := by have : u.1 < nΩ + 1 := u.2; omega
      rcases hloc_idx u.1 hu_lt with ⟨m, h1, h2⟩
      rw [hom_step m] at h2; exact ⟨m, h1, le_of_lt h2⟩
  rcases hblk_u with ⟨m, hlo, hhi⟩
  let r := rOf m
  have h0 : (ι x r).1 = 0 := by rw [hx]; exact hι0 r
  rw [hι_val, hmr m] at h0
  have h0' : (∑ q, x q • (pVec m q).1) = 0 := by
    simpa [← mul_smul, ← mul_pow] using congrArg ((-1 : K) ^ m.1 • ·) h0
  exact btOmega_pVec_coord K T x u (omOff m.1) (fm m) (tm m) (c0Of m) (jOf (rOf m))
    (dOf (rOf m)) hlo hhi (hc0_pos m) (hc0_sum m) (htm_lt m)
    (fun q => (pVec m q).1) (hpVec_def m) h0'

private lemma btOmega_valid_of_blocks (T : BrauerTree) (sΩ : BTStr T)
    (hc0 : btColor T sΩ.1.fst = false) {k : ℕ}
    (dM : Fin k → T.tree.Dart) (fm tm : Fin k → ℕ) (omOff : ℕ → ℕ)
    (hom_step : ∀ m : Fin k, omOff (m.1 + 1) = omOff m.1 + fm m + tm m)
    (hom_tot : omOff k = sΩ.2.length)
    (hom_le : ∀ m ≤ k, omOff m ≤ sΩ.2.length)
    (hloc_idx : ∀ p < sΩ.2.length, ∃ m : Fin k, omOff m.1 ≤ p ∧ p < omOff (m.1 + 1))
    (hfm_pos : ∀ m : Fin k, 0 < m.1 → 1 ≤ fm m)
    (htm_pos : ∀ m : Fin k, m.1 + 1 < k → 1 ≤ tm m)
    (hfm_lt : ∀ m : Fin k, fm m < T.valency (dM m).fst)
    (htm_lt : ∀ m : Fin k, tm m < T.valency (dM m).snd)
    (hbsΩ_blk : ∀ m : Fin k,
      (∀ t (ht : t < fm m), sΩ.2[omOff m.1 + t]'(by
        have := hom_step m; have := hom_le (m.1 + 1) m.2; omega) = false) ∧
      (∀ t (ht : t < tm m), sΩ.2[omOff m.1 + fm m + t]'(by
        have := hom_step m; have := hom_le (m.1 + 1) m.2; omega) = true))
    (hdf_blk : ∀ (m : Fin k) t, t ≤ fm m → (btDarts T sΩ.1 sΩ.2 (omOff m.1 + t)).fst = (dM m).fst)
    (hds_blk : ∀ (m : Fin k) t, t ≤ tm m →
      (btDarts T sΩ.1 sΩ.2 (omOff m.1 + fm m + t)).snd = (dM m).snd) :
    btValid T sΩ :=
  ⟨hc0, fun p r b hr hpr hall => by
    rcases hloc_idx p (by omega) with ⟨m, hlo, hhi⟩; rw [hom_step m] at hhi
    by_cases hpf : p < omOff m.1 + fm m
    · have hb : b = false := (hall 0 hr).symm.trans
        ((getElem_congr_idx (by omega)).trans ((hbsΩ_blk m).1 (p - omOff m.1) (by omega)))
      subst hb
      have hle : p + r ≤ omOff m.1 + fm m := Classical.byContradiction fun hg => by
        by_cases htm0 : 0 < tm m
        · have ht := (hbsΩ_blk m).2 0 htm0
          have hf : sΩ.2[omOff m.1 + fm m]'(by
              have := hom_step m; have := hom_le (m.1 + 1) m.2; omega) = false :=
            (getElem_congr_idx (by omega)).trans (hall (omOff m.1 + fm m - p) (by omega))
          exact Bool.false_ne_true (hf.symm.trans ht)
        · have hmk : m.1 + 1 = k := Classical.byContradiction fun hne => by
            have := htm_pos m (by omega); omega
          have htot' : omOff (m.1 + 1) = sΩ.2.length := hmk.symm ▸ hom_tot
          have hst := hom_step m; omega
      have hdf : (btDarts T sΩ.1 sΩ.2 p).fst = (dM m).fst :=
        (congrArg (fun q => (btDarts T sΩ.1 sΩ.2 q).fst)
          (show p = omOff m.1 + (p - omOff m.1) by omega)).trans (hdf_blk m _ (by omega))
      have := hfm_lt m; dsimp only [btRunVert]
      rw [if_neg Bool.false_ne_true, hdf]; omega
    · have hb : b = true := (hall 0 hr).symm.trans
        ((getElem_congr_idx (by omega)).trans
          ((hbsΩ_blk m).2 (p - (omOff m.1 + fm m)) (by omega)))
      subst hb
      have hle : p + r ≤ omOff m.1 + fm m + tm m := Classical.byContradiction fun hg => by
        by_cases hmk : m.1 + 1 < k
        · let m1 : Fin k := ⟨m.1 + 1, hmk⟩
          have hidx1 : omOff m.1 + fm m + tm m = omOff m1.1 + 0 :=
            (hom_step m).symm.trans (add_zero _).symm
          have hlt_b : omOff m.1 + fm m + tm m < sΩ.2.length := by omega
          have hf : sΩ.2[omOff m.1 + fm m + tm m]'hlt_b = false :=
            (getElem_congr_idx hidx1).trans ((hbsΩ_blk m1).1 0 (hfm_pos m1 (Nat.succ_pos _)))
          have ht : sΩ.2[omOff m.1 + fm m + tm m]'hlt_b = true :=
            (getElem_congr_idx (by omega)).trans
              (hall (omOff m.1 + fm m + tm m - p) (by omega))
          exact Bool.false_ne_true (hf.symm.trans ht)
        · have htot' : omOff (m.1 + 1) = sΩ.2.length :=
            (show m.1 + 1 = k by omega).symm ▸ hom_tot
          have hst := hom_step m; omega
      have hds' : (btDarts T sΩ.1 sΩ.2 p).snd = (dM m).snd :=
        (congrArg (fun q => (btDarts T sΩ.1 sΩ.2 q).snd)
          (show p = omOff m.1 + fm m + (p - (omOff m.1 + fm m)) by omega)).trans
          (hds_blk m _ (by omega))
      have := htm_lt m; dsimp only [btRunVert]
      rw [if_pos rfl, hds']; omega⟩

private lemma btOmega_cyc_smul_top (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s)
    (htop_le : ∀ r : Fin (btPeaks s.2).length,
      btPkOff (btPeaks s.2) r.1 + ((btPeaks s.2)[r.1]'r.2).1 +
        ((btPeaks s.2)[r.1]'r.2).2 ≤ s.2.length)
    (hds_col : ∀ q ≤ s.2.length, btColor T (btDarts T s.1 s.2 q).fst = false)
    (hd_j : ∀ r : Fin (btPeaks s.2).length,
      let top := btPkOff (btPeaks s.2) r.1 + ((btPeaks s.2)[r.1]'r.2).1
      btD0s T (btDIdx T (btDarts T s.1 s.2 top)) = btDarts T s.1 s.2 top)
    (hpk_t : ∀ (r : Fin (btPeaks s.2).length) t (ht : t < ((btPeaks s.2)[r.1]'r.2).1),
      s.2[btPkOff (btPeaks s.2) r.1 + t]'(lt_of_lt_of_le
        (Nat.add_lt_add_left ht _) (Nat.le_trans (Nat.le_add_right _ _) (htop_le r))) = true)
    (hpk_f : ∀ (r : Fin (btPeaks s.2).length) t (ht : t < ((btPeaks s.2)[r.1]'r.2).2),
      s.2[btPkOff (btPeaks s.2) r.1 + ((btPeaks s.2)[r.1]'r.2).1 + t]'(lt_of_lt_of_le
        (Nat.add_lt_add_left ht _) (htop_le r)) = false)
    (hds_f : ∀ (r : Fin (btPeaks s.2).length) c, c ≤ ((btPeaks s.2)[r.1]'r.2).2 →
      let top := btPkOff (btPeaks s.2) r.1 + ((btPeaks s.2)[r.1]'r.2).1
      btDarts T s.1 s.2 (top + c) = (btPrev T)^[c] (btDarts T s.1 s.2 top))
    (hds_t : ∀ (r : Fin (btPeaks s.2).length) c, c ≤ ((btPeaks s.2)[r.1]'r.2).1 →
      let top := btPkOff (btPeaks s.2) r.1 + ((btPeaks s.2)[r.1]'r.2).1
      btDarts T s.1 s.2 (top - c) = ((btPrev T)^[c] (btDarts T s.1 s.2 top).symm).symm) :
    let _ := btStrModInst K T s hs
    let ps := btPeaks s.2
    let aOf (r : Fin ps.length) : ℕ := (ps[r.1]'r.2).1
    let bOf (r : Fin ps.length) : ℕ := (ps[r.1]'r.2).2
    let topOf (r : Fin ps.length) : ℕ := btPkOff ps r.1 + aOf r
    let dOf (r : Fin ps.length) : T.tree.Dart := btDarts T s.1 s.2 (topOf r)
    (∀ (r : Fin ps.length) c,
      btCyc K T c ((btPrev T)^[c] (dOf r)) •
        (Pi.single (⟨topOf r, Nat.lt_succ_of_le
          (le_trans (Nat.le_add_right _ _) (htop_le r))⟩ : Fin (s.2.length + 1)) (1 : K) :
          btStrSpace K s) =
      if hc : c ≤ bOf r then
        (Pi.single ⟨topOf r + c, Nat.lt_succ_of_le
          (le_trans (Nat.add_le_add_left hc _) (htop_le r))⟩ (1 : K) : btStrSpace K s)
      else 0) ∧
    (∀ (r : Fin ps.length) c,
      btCyc K T c ((btPrev T)^[c] (dOf r).symm) •
        (Pi.single (⟨topOf r, Nat.lt_succ_of_le
          (le_trans (Nat.le_add_right _ _) (htop_le r))⟩ : Fin (s.2.length + 1)) (1 : K) :
          btStrSpace K s) =
      if _ : c ≤ aOf r then
        (Pi.single ⟨topOf r - c, Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _)
          (le_trans (Nat.le_add_right _ _) (htop_le r)))⟩ (1 : K) : btStrSpace K s)
      else 0) := by
  classical
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
  rcases btStrAct_gen K T s hs with ⟨hEs, hAfs, hAts, _⟩
  rcases btRel_basic K T with ⟨_, _, _, _, htgt, _, _, _, hadd, _, _, _⟩
  let n := s.2.length; let ds := btDarts T s.1 s.2
  let ps := btPeaks s.2; let k := ps.length
  rcases btPeaks_spec s.2 with ⟨_, _, hpk_b1, hpk_a1, hpk_tot, hpk_blk⟩
  let aOf (r : Fin k) : ℕ := (ps[r.1]'r.2).1
  let bOf (r : Fin k) : ℕ := (ps[r.1]'r.2).2
  let topOf (r : Fin k) : ℕ := btPkOff ps r.1 + aOf r
  let dOf (r : Fin k) : T.tree.Dart := ds (topOf r)
  let jOf (r : Fin k) : Fin T.numEdges := btDIdx T (dOf r)
  have hpfst : ∀ c (x : T.tree.Dart), ((btPrev T)^[c] x).fst = x.fst := by
    intro c; induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro x; rw [Function.iterate_succ_apply']
      exact (congrArg (fun z : T.tree.Dart => z.fst) (btNext_prev T _)).trans (ih x)
  have hcyc1 : ∀ x : T.tree.Dart, btCyc K T 1 x = btA K T x := fun x => by
    dsimp only [btCyc, brauerCyclePath]; rw [map_mul]; change btA K T x * _ = btA K T x
    simpa [btE, btDIdx, (btEdgeEquiv T).apply_symm_apply] using htgt x
  have htl : ∀ r : Fin k, topOf r + bOf r ≤ n := htop_le
  have htg : ∀ r : Fin k, aOf r ≤ topOf r := fun _ => Nat.le_add_left _ _
  have hcyc_s0 : ∀ (r : Fin k) c,
      btCyc K T c ((btPrev T)^[c] (dOf r)) •
        (Pi.single (⟨topOf r, by have := htl r; omega⟩ : Fin (n + 1)) (1 : K) :
          btStrSpace K s) =
      if hc : c ≤ bOf r then
        (Pi.single ⟨topOf r + c, by have := htl r; omega⟩ (1 : K) : btStrSpace K s)
      else 0 := by
    intro r c; induction c with
    | zero =>
      have he0 : btCyc K T 0 (dOf r) = btE K T (jOf r) := by
        dsimp only [btCyc, brauerCyclePath, btE, jOf, btDIdx]
        simp [(btEdgeEquiv T).apply_symm_apply]
      dsimp only [Function.iterate_zero, id_eq]; rw [he0, dif_pos (Nat.zero_le _)]
      ext q; rw [hEs, hd_j r]
      by_cases hq : q = ⟨topOf r, by have := htl r; omega⟩
      · subst hq
        have h0eq : (⟨topOf r + 0, by have := htl r; omega⟩ : Fin (n + 1)) =
            ⟨topOf r, by have := htl r; omega⟩ := Fin.ext (Nat.add_zero _)
        rw [h0eq, Pi.single_eq_same]; exact if_pos rfl
      · have hq' : q ≠ ⟨topOf r + 0, by have := htl r; omega⟩ := by simpa using hq
        rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq', ite_self]
    | succ c ih =>
      have hcol : btColor T ((btPrev T)^[c + 1] (dOf r)).fst = false := by
        rw [hpfst]; exact hds_col (topOf r) (by have := htl r; omega)
      have hcm : btCyc K T (c + 1) ((btPrev T)^[c + 1] (dOf r)) =
          btA K T ((btPrev T)^[c + 1] (dOf r)) * btCyc K T c ((btPrev T)^[c] (dOf r)) := by
        have h1 := hadd 1 c ((btPrev T)^[c + 1] (dOf r))
        have hc1 := hcyc1 ((btPrev T)^[c + 1] (dOf r))
        have hnx : T.nextDart ((btPrev T)^[c + 1] (dOf r)) = (btPrev T)^[c] (dOf r) := by
          rw [Function.iterate_succ_apply', btNext_prev]
        rw [Nat.add_comm 1 c, hc1, Function.iterate_one, hnx] at h1; exact h1
      rw [hcm, mul_smul, ih]
      by_cases hc : c + 1 ≤ bOf r
      · rw [dif_pos (by omega), dif_pos hc]; ext q; rw [hAfs _ _ q hcol]
        by_cases hq : q.1 = topOf r + (c + 1)
        · rw [dif_pos (by omega)]
          have hqlt : q.1 < n + 1 := q.2; have : k = ps.length := rfl
          rw [if_pos ⟨by
                have h0 := hpk_f r c (Nat.lt_of_succ_le hc)
                exact (getElem_congr_idx
                  (show q.1 - 1 = btPkOff ps r.1 + aOf r + c by
                    have : topOf r = btPkOff ps r.1 + aOf r := rfl; omega)).trans h0,
              by rw [hq]; exact (hds_f r (c + 1) hc).symm⟩,
            show (⟨q.1 - 1, _⟩ : Fin (n + 1)) = ⟨topOf r + c, by have := htl r; omega⟩ from
              Fin.ext (show q.1 - 1 = topOf r + c by omega),
            Pi.single_eq_same]; symm
          exact (congrArg (Pi.single ⟨topOf r + (c + 1), by have := htl r; omega⟩ (1 : K))
            (Fin.ext hq : q = _)).trans (Pi.single_eq_same _ _)
        · rw [Pi.single_eq_of_ne fun h => hq (congrArg Fin.val h)]
          split_ifs with u1 u2
          · apply Pi.single_eq_of_ne; intro h
            exact hq (by have h0 : q.1 - 1 = topOf r + c := congrArg Fin.val h; omega)
          · rfl
          · rfl
      · rw [dif_neg hc]; by_cases hc0 : c = bOf r
        · rw [dif_pos (by omega)]; ext q; rw [hAfs _ _ q hcol, Pi.zero_apply]
          split_ifs with u1 u2
          · apply Pi.single_eq_of_ne; intro he
            have hqe : q.1 - 1 = topOf r + bOf r := by
              have := congrArg Fin.val he; dsimp at this; omega
            have hst_r : btPkOff ps (r.1 + 1) = topOf r + bOf r := (hpk_blk r.1 r.2).1
            have hr1 : r.1 + 1 < k := Classical.byContradiction fun hge => by
              have hqlt : q.1 < n + 1 := q.2; have : k = ps.length := rfl
              rw [show r.1 + 1 = k by have : r.1 < k := r.2; omega, hpk_tot] at hst_r; omega
            have ht := hpk_t ⟨r.1 + 1, hr1⟩ 0 (hpk_a1 (r.1 + 1) hr1 (Nat.succ_pos _))
            have hf : s.2[topOf r + bOf r]'(by have := htl r; omega) = false := by
              simpa [hqe] using u2.1
            exact Bool.false_ne_true
              (hf.symm.trans ((getElem_congr_idx (by rw [← hst_r, add_zero])).trans ht))
          · rfl
          · rfl
        · rw [dif_neg (by omega), smul_zero]
  have hcyc_s1 : ∀ (r : Fin k) c,
      btCyc K T c ((btPrev T)^[c] (dOf r).symm) •
        Pi.single (⟨topOf r, by have := htl r; omega⟩ : Fin (n + 1)) (1 : K) =
      if hc : c ≤ aOf r then
        (Pi.single ⟨topOf r - c, by have := htl r; omega⟩ (1 : K) : btStrSpace K s)
      else 0 := by
    intro r c; induction c with
    | zero =>
      have he0 : btCyc K T 0 (dOf r).symm = btE K T (jOf r) := by
        dsimp only [btCyc, brauerCyclePath, btE, jOf]
        rw [← btDIdx_symm T (dOf r)]; simp [btDIdx, (btEdgeEquiv T).apply_symm_apply]
      dsimp only [Function.iterate_zero, id_eq]; rw [he0, dif_pos (Nat.zero_le _)]
      ext q; rw [hEs, hd_j r]
      by_cases hq : q = ⟨topOf r, by have := htl r; omega⟩
      · subst hq
        have h0eq : (⟨topOf r - 0, by have := htl r; omega⟩ : Fin (n + 1)) =
            ⟨topOf r, by have := htl r; omega⟩ := Fin.ext (Nat.sub_zero _)
        rw [h0eq, Pi.single_eq_same]; exact if_pos rfl
      · have hq' : q ≠ ⟨topOf r - 0, by have := htl r; omega⟩ := by simpa using hq
        rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq', ite_self]
    | succ c ih =>
      have hcol : btColor T ((btPrev T)^[c + 1] (dOf r).symm).fst = true := by
        rw [hpfst]; have h1 := btColor_adj T (dOf r).adj
        rw [hds_col (topOf r) (by have := htl r; omega)] at h1; exact h1
      have hcm : btCyc K T (c + 1) ((btPrev T)^[c + 1] (dOf r).symm) =
          btA K T ((btPrev T)^[c + 1] (dOf r).symm) *
            btCyc K T c ((btPrev T)^[c] (dOf r).symm) := by
        have h1 := hadd 1 c ((btPrev T)^[c + 1] (dOf r).symm)
        have hnx : T.nextDart ((btPrev T)^[c + 1] (dOf r).symm) =
            (btPrev T)^[c] (dOf r).symm := by
          rw [Function.iterate_succ_apply', btNext_prev]
        rw [Nat.add_comm 1 c, hcyc1, Function.iterate_one, hnx] at h1; exact h1
      rw [hcm, mul_smul, ih]
      by_cases hc : c + 1 ≤ aOf r
      · rw [dif_pos (by omega), dif_pos hc]; ext q; rw [hAts _ _ q hcol]
        by_cases hq : q.1 = topOf r - (c + 1)
        · have hql : q.1 < s.2.length := by
            have h1 : topOf r + bOf r ≤ s.2.length := htl r
            have h2 : aOf r ≤ topOf r := htg r
            omega
          rw [dif_pos hql]
          have hqt : s.2[q.1]'hql = true := by
            have hidx : q.1 = btPkOff (btPeaks s.2) r.1 + (aOf r - (c + 1)) := by
              have h0 : topOf r = btPkOff (btPeaks s.2) r.1 + aOf r := rfl
              omega
            have hlt_a : aOf r - (c + 1) < (btPeaks s.2)[r.1].1 := by
              change aOf r - (c + 1) < aOf r; omega
            simpa only [hidx] using hpk_t r (aOf r - (c + 1)) hlt_a
          have htc_lt : topOf r - c < n + 1 := by have := htl r; omega
          rw [if_pos ⟨hqt, by
              have hd0 : btDarts T s.1 s.2 (topOf r - (c + 1)) =
                ((btPrev T)^[c + 1] (dOf r).symm).symm := hds_t r (c + 1) hc
              rw [hq, hd0, SimpleGraph.Dart.symm_symm]⟩,
            show (⟨q.1 + 1, _⟩ : Fin (n + 1)) = ⟨topOf r - c, htc_lt⟩ from
              Fin.ext (show q.1 + 1 = topOf r - c by
                have := htg r; omega),
            Pi.single_eq_same]; symm
          exact (congrArg (Pi.single ⟨topOf r - (c + 1), by have := htl r; omega⟩ (1 : K))
            (Fin.ext hq : q = _)).trans (Pi.single_eq_same _ _)
        · rw [Pi.single_eq_of_ne fun h => hq (congrArg Fin.val h)]
          split_ifs with u1 u2
          · apply Pi.single_eq_of_ne; intro h
            exact hq (by
              have h0 : q.1 + 1 = topOf r - c := congrArg Fin.val h
              have := htg r; omega)
          · rfl
          · rfl
      · rw [dif_neg hc]; by_cases hc0 : c = aOf r
        · rw [dif_pos (by omega)]; ext q; rw [hAts _ _ q hcol, Pi.zero_apply]
          split_ifs with u1 u2
          · apply Pi.single_eq_of_ne; intro he
            have hqe : q.1 + 1 = btPkOff ps r.1 := by
              have h0 : q.1 + 1 = topOf r - c := congrArg Fin.val he
              have : topOf r = btPkOff ps r.1 + aOf r := rfl; omega
            have hrp : 0 < r.1 := Classical.byContradiction fun h0 => by
              simp [show r.1 = 0 by omega, btPkOff] at hqe
            have hrl : r.1 < ps.length := r.2
            let rm : Fin k := ⟨r.1 - 1, by omega⟩
            have hb1 : 1 ≤ bOf rm := hpk_b1 rm.1 (by change r.1 - 1 + 1 < ps.length; omega)
            have hf := hpk_f rm (bOf rm - 1) (Nat.sub_lt_of_pos_le Nat.one_pos hb1)
            have hidx : topOf rm + (bOf rm - 1) = q.1 := by
              have hst : btPkOff ps (rm.1 + 1) = topOf rm + bOf rm := (hpk_blk rm.1 rm.2).1
              rw [show rm.1 + 1 = r.1 by change r.1 - 1 + 1 = r.1; omega] at hst; omega
            exact Bool.false_ne_true
              (((getElem_congr_idx hidx.symm).trans hf : s.2[q.1]'u1 = false).symm.trans u2.1)
          · rfl
          · rfl
        · rw [dif_neg (by omega), smul_zero]
  exact ⟨hcyc_s0, hcyc_s1⟩

lemma btOmega_cover (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) :
    ∃ hsΩ : btValid T (btOmega T s),
      let _ := btStrModInst K T s hs; let _ := btStrModInst K T (btOmega T s) hsΩ
      ∃ (k : ℕ) (js : Fin k → Fin T.numEdges)
        (ι : btStrSpace K (btOmega T s) →ₗ[BrauerTreeAlgebra K T] ∀ r : Fin k, btProj K T (js r))
        (π : (∀ r : Fin k, btProj K T (js r)) →ₗ[BrauerTreeAlgebra K T] btStrSpace K s),
        Function.Injective ι ∧ Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  have hval := btValency_spec T
  rcases btDarts_basic T with ⟨_, hd_step, _, _, _⟩
  rcases btD0s_spec T with ⟨_, _, _, _, hd0_idx⟩
  rcases btRel_basic K T with
    ⟨hidem, horth, _, hsrc, htgt, _, hAe, horthA, hadd, hsoc, hAsoc, _⟩
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  let n := s.2.length; let ds := btDarts T s.1 s.2
  let ps := btPeaks s.2; let k := ps.length
  rcases btPeaks_spec s.2 with ⟨hk_pos, _, hpk_b1, hpk_a1, hpk_tot, hpk_blk⟩
  have hpk_le : ∀ r ≤ k, btPkOff ps r ≤ n := fun r _ => by
    have h0 : btPkOff ps r ≤ btPkOff ps k := by
      let mp := ps.map (fun p => p.1 + p.2)
      change ((ps.take r).map (fun p => p.1 + p.2)).sum ≤
        ((ps.take k).map (fun p => p.1 + p.2)).sum
      rw [List.map_take, List.map_take]
      change (mp.take r).sum ≤ (mp.take k).sum
      have htk : mp.take k = mp := List.take_of_length_le (by simp [mp, k])
      rw [htk]; conv_rhs => rw [← List.take_append_drop r mp]
      rw [List.sum_append]; exact Nat.le_add_right _ _
    exact h0.trans (le_of_eq hpk_tot)
  have hds_col : ∀ q ≤ n, btColor T (ds q).fst = false := by
    intro q; induction q with
    | zero => intro _; simpa [ds, btDarts] using hs.1
    | succ q ih =>
      intro hq; dsimp only [ds]
      rw [hd_step s.1 s.2 q (by omega), (btStep_spec T _ _).2.2.1]; exact ih (by omega)
  let aOf (r : Fin k) : ℕ := (ps[r.1]'r.2).1
  let bOf (r : Fin k) : ℕ := (ps[r.1]'r.2).2
  let topOf (r : Fin k) : ℕ := btPkOff ps r.1 + aOf r
  have htop_le : ∀ r : Fin k, topOf r + bOf r ≤ n := fun r => by
    have h1 : btPkOff ps (r.1 + 1) = btPkOff ps r.1 + aOf r + bOf r := (hpk_blk r.1 r.2).1
    have h2 := hpk_le (r.1 + 1) r.2; dsimp only [topOf]; omega
  have hpk_t : ∀ (r : Fin k) t (ht : t < aOf r),
      s.2[btPkOff ps r.1 + t]'(by have := htop_le r; dsimp [topOf] at this; omega) = true :=
    fun r t ht => ((hpk_blk r.1 r.2).2.1 t ht).2
  have hpk_f : ∀ (r : Fin k) t (ht : t < bOf r),
      s.2[topOf r + t]'(by have := htop_le r; omega) = false :=
    fun r t ht => ((hpk_blk r.1 r.2).2.2 t ht).2
  let dOf (r : Fin k) : T.tree.Dart := ds (topOf r)
  let jOf (r : Fin k) : Fin T.numEdges := btDIdx T (dOf r)
  have hd_j : ∀ r : Fin k, btD0s T (jOf r) = dOf r := fun r =>
    (btDIdx_spec T (dOf r)).2.2.2 (hds_col (topOf r) (by have := htop_le r; omega))
  let v0 (r : Fin k) : ℕ := T.valency (dOf r).fst
  let v1 (r : Fin k) : ℕ := T.valency (dOf r).snd
  have ha_lt : ∀ r : Fin k, aOf r < v1 r := fun r => by
    rcases Nat.eq_zero_or_pos (aOf r) with h0 | hp
    · rw [h0]; exact (hval.2.1 _).2.2
    · have hsnd : ∀ c ≤ aOf r, (ds (topOf r - c)).snd = (dOf r).snd := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih =>
          intro hc
          have htr : aOf r ≤ topOf r := Nat.le_add_left _ _
          have hs0 := hd_step s.1 s.2 (topOf r - (c + 1)) (by have := htop_le r; omega)
          rw [show topOf r - (c + 1) + 1 = topOf r - c by omega,
            show s.2[topOf r - (c + 1)]'(by have := htop_le r; omega) = true from
              (getElem_congr_idx (by dsimp [topOf]; omega)).trans
                (hpk_t r (aOf r - (c + 1)) (by omega))] at hs0
          exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
      have hb := hs.2 (btPkOff ps r.1) (aOf r) true hp
        (by have := htop_le r; dsimp [topOf] at this; omega) (hpk_t r)
      have hs0 : (ds (btPkOff ps r.1)).snd = (dOf r).snd :=
        (congrArg (fun z : T.tree.Dart => z.snd)
          (congrArg ds (show btPkOff ps r.1 = topOf r - aOf r by dsimp [topOf]; omega))).trans
          (hsnd (aOf r) le_rfl)
      dsimp only [btRunVert] at hb; rw [if_pos rfl, hs0] at hb; exact hb
  have hb_lt : ∀ r : Fin k, bOf r < v0 r := fun r => by
    rcases Nat.eq_zero_or_pos (bOf r) with h0 | hp
    · rw [h0]; exact (hval.2.1 _).2.2
    · simpa [btRunVert] using hs.2 (topOf r) (bOf r) false hp (htop_le r) (hpk_f r)
  have hds_f : ∀ (r : Fin k) c, c ≤ bOf r → ds (topOf r + c) = (btPrev T)^[c] (dOf r) := by
    intro r c; induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc; dsimp only [ds]
      rw [show topOf r + (c + 1) = (topOf r + c) + 1 by omega,
        hd_step s.1 s.2 (topOf r + c) (by have := htop_le r; omega), hpk_f r c (by omega),
        show btDarts T s.1 s.2 (topOf r + c) = (btPrev T)^[c] (dOf r) from ih (by omega),
        Function.iterate_succ_apply']; rfl
  have hds_t : ∀ (r : Fin k) c, c ≤ aOf r →
      ds (topOf r - c) = ((btPrev T)^[c] (dOf r).symm).symm := by
    intro r c; induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      have htr : aOf r ≤ topOf r := Nat.le_add_left _ _
      have hs0 := hd_step s.1 s.2 (topOf r - (c + 1)) (by have := htop_le r; omega)
      rw [show topOf r - (c + 1) + 1 = topOf r - c by omega,
        show s.2[topOf r - (c + 1)]'(by have := htop_le r; omega) = true from
          (getElem_congr_idx (by dsimp [topOf]; omega)).trans
            (hpk_t r (aOf r - (c + 1)) (by omega)),
        show btDarts T s.1 s.2 (topOf r - c) = ((btPrev T)^[c] (dOf r).symm).symm from
          ih (by omega)] at hs0
      have := congrArg (fun x => btStepInv T x true) hs0
      rw [(btStep_spec T _ true).1] at this
      simpa [btStepInv, Function.iterate_succ_apply'] using this.symm
  have hnx_pr : ∀ c (x : T.tree.Dart), (T.nextDart)^[c] ((btPrev T)^[c] x) = x := by
    intro c; induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, btNext_prev]
  have hprev_per : ∀ d : T.tree.Dart, (btPrev T)^[T.valency d.fst] d = d := fun d =>
    (Function.Bijective.iterate (btNextEquiv T).bijective (T.valency d.fst)).1
      (by change (T.nextDart)^[T.valency d.fst] _ = (T.nextDart)^[T.valency d.fst] d
          rw [(hval.2.2.2 d).1, hnx_pr])
  have hpfst : ∀ c (x : T.tree.Dart), ((btPrev T)^[c] x).fst = x.fst := by
    intro c; induction c with
    | zero => intro _; rfl
    | succ c ih => intro x; rw [Function.iterate_succ_apply']; exact ih x
  let sΩ := btOmega T s; let nΩ := sΩ.2.length; let dsΩ := btDarts T sΩ.1 sΩ.2
  let rOf (m : Fin k) : Fin k := ⟨k - 1 - m.1, by omega⟩
  let fm (m : Fin k) : ℕ :=
    if m.1 = 0 then v0 (rOf m) - 1 - bOf (rOf m) else v0 (rOf m) - bOf (rOf m)
  let tm (m : Fin k) : ℕ :=
    if (rOf m).1 = 0 then v1 (rOf m) - 1 - aOf (rOf m) else v1 (rOf m) - aOf (rOf m)
  let blk (m : Fin k) : List Bool := List.replicate (fm m) false ++ List.replicate (tm m) true
  have hsΩ_bs : sΩ.2 = (List.finRange k).flatMap blk := rfl
  let omOff (m : ℕ) : ℕ := (((List.finRange k).take m).map fun x => fm x + tm x).sum
  have hom_0 : omOff 0 = 0 := rfl
  have hom_step : ∀ m : Fin k, omOff (m.1 + 1) = omOff m.1 + fm m + tm m := fun m => by
    have htk : (List.finRange k).take (m.1 + 1) = (List.finRange k).take m.1 ++ [m] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [m.2])]; simp
    dsimp only [omOff]; rw [htk]; simp [add_assoc]
  have hom_mono : ∀ a b, a ≤ b → omOff a ≤ omOff b := fun a b hab => by
    dsimp [omOff]
    rw [show (List.finRange k).take b = (List.finRange k).take a ++
      ((List.finRange k).drop a).take (b - a) by
      rw [← List.take_add, show a + (b - a) = b by omega]]; simp
  have hfl_len : ∀ l : List (Fin k), (l.flatMap blk).length = (l.map fun x => fm x + tm x).sum :=
    by intro l; induction l with | nil => rfl | cons x tl ih => simp [blk, ih, add_assoc]
  have hom_tot : omOff k = nΩ := by
    dsimp [omOff, nΩ]; rw [hsΩ_bs, hfl_len, List.take_of_length_le (by simp)]
  have hom_le : ∀ m ≤ k, omOff m ≤ nΩ := fun m hm => hom_tot ▸ hom_mono m k hm
  have hfm_pos : ∀ m : Fin k, 0 < m.1 → 1 ≤ fm m ∧ fm m < v0 (rOf m) := fun m hm => by
    have h1 := hb_lt (rOf m)
    have h2 : 1 ≤ bOf (rOf m) := hpk_b1 (rOf m).1 (by
      have hm2 : m.1 < k := m.2; change k - 1 - m.1 + 1 < k; omega)
    dsimp only [fm]; rw [if_neg (Nat.ne_of_gt hm)]; omega
  have htm_pos : ∀ m : Fin k, m.1 + 1 < k → 1 ≤ tm m ∧ tm m < v1 (rOf m) := fun m hm => by
    have h1 := ha_lt (rOf m)
    have h2 : 1 ≤ aOf (rOf m) := hpk_a1 (rOf m).1 (rOf m).2 (by dsimp [rOf]; omega)
    have hnz : (rOf m).1 ≠ 0 := by dsimp [rOf]; omega
    dsimp only [tm]; rw [if_neg hnz]; omega
  have hfm_lt : ∀ m : Fin k, fm m < v0 (rOf m) := fun m => by
    by_cases h0 : m.1 = 0
    · have := hb_lt (rOf m); dsimp [fm]; rw [if_pos h0]; omega
    · exact (hfm_pos m (Nat.pos_of_ne_zero h0)).2
  have htm_lt : ∀ m : Fin k, tm m < v1 (rOf m) := fun m => by
    by_cases h1 : m.1 + 1 < k
    · exact (htm_pos m h1).2
    · have := ha_lt (rOf m); dsimp [tm]; rw [if_pos (by dsimp [rOf]; omega)]; omega
  have hbsΩ_blk : ∀ (m : Fin k),
      (∀ t (ht : t < fm m), sΩ.2[omOff m.1 + t]'(by
        have := hom_step m; have := hom_le (m.1 + 1) m.2; omega) = false) ∧
      (∀ t (ht : t < tm m), sΩ.2[omOff m.1 + fm m + t]'(by
        have := hom_step m; have := hom_le (m.1 + 1) m.2; omega) = true) := fun m => by
    have hsp : (List.finRange k).flatMap blk =
        (((List.finRange k).take m.1).flatMap blk) ++
          (blk m ++ (((List.finRange k).drop (m.1 + 1)).flatMap blk)) := by
      conv_lhs => rw [← List.take_append_drop m.1 (List.finRange k),
        List.drop_eq_getElem_cons (by simp [m.2])]
      simp [List.flatMap_append]
    have hpre : (((List.finRange k).take m.1).flatMap blk).length = omOff m.1 := hfl_len _
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [hsΩ_bs, hsp]
      rw [List.getElem_append_right (by rw [hpre]; omega),
        List.getElem_append_left (by rw [hpre]; simp [blk]; omega)]
      simp only [hpre, add_tsub_cancel_left, blk]
      rw [List.getElem_append_left (by simp only [List.length_replicate]; exact ht)]; simp
    · simp only [hsΩ_bs, hsp]
      rw [List.getElem_append_right (by rw [hpre]; omega),
        List.getElem_append_left (by rw [hpre]; simp [blk]; omega)]
      simp only [hpre, blk]; rw [List.getElem_append_right (by simp; omega)]; simp
  have hdsΩ_blk : ∀ (m : Fin k),
      (∀ t ≤ fm m, dsΩ (omOff m.1 + t) =
        (btPrev T)^[(if m.1 = 0 then bOf (rOf m) + 1 else bOf (rOf m)) + t] (dOf (rOf m))) ∧
      (∀ t ≤ tm m, dsΩ (omOff m.1 + fm m + t) =
        ((btPrev T)^[v1 (rOf m) - t] (dOf (rOf m)).symm).symm) := by
    intro ⟨mv, hmv⟩; induction mv with
    | zero =>
      let m0 : Fin k := ⟨0, hmv⟩
      have hf : ∀ t ≤ fm m0, dsΩ (0 + t) = (btPrev T)^[bOf (rOf m0) + 1 + t] (dOf (rOf m0)) := by
        intro t; induction t with
        | zero =>
          intro _; simp only [add_zero, dsΩ, sΩ, btOmega, btDarts, btStep]
          have hlast : topOf (rOf m0) + bOf (rOf m0) = n := by
            have h1 : btPkOff ps ((rOf m0).1 + 1) =
                btPkOff ps (rOf m0).1 + aOf (rOf m0) + bOf (rOf m0) :=
              (hpk_blk (rOf m0).1 (rOf m0).2).1
            have hr0 : (rOf m0).1 + 1 = k := by dsimp [rOf, m0]; omega
            rw [hr0, hpk_tot] at h1; dsimp only [topOf]; omega
          have hdn : ds s.2.length = (btPrev T)^[bOf (rOf m0)] (dOf (rOf m0)) :=
            (congrArg ds hlast.symm).trans (hds_f (rOf m0) _ le_rfl)
          change btPrev T (ds s.2.length) = _
          rw [hdn, ← Function.iterate_succ_apply' (btPrev T)]
        | succ t ih =>
          intro ht
          have hlt0 : t < sΩ.2.length := by
            have h1 : omOff 1 = omOff 0 + fm m0 + tm m0 := hom_step m0
            have h2 := hom_le 1 hmv; have h0 := hom_0; change t < nΩ; omega
          have hbf0 : sΩ.2[t]'hlt0 = false :=
            (getElem_congr_idx (by rw [hom_0, zero_add])).trans ((hbsΩ_blk m0).1 t (by omega))
          have hih0 : btDarts T sΩ.1 sΩ.2 t =
              (btPrev T)^[bOf (rOf m0) + 1 + t] (dOf (rOf m0)) := by
            simpa only [zero_add] using ih (by omega)
          dsimp only [dsΩ]; rw [zero_add, hd_step sΩ.1 sΩ.2 t hlt0, hbf0, hih0,
            show bOf (rOf m0) + 1 + (t + 1) = (bOf (rOf m0) + 1 + t) + 1 by omega,
            Function.iterate_succ_apply']; rfl
      have hmid : dsΩ (0 + fm m0) = dOf (rOf m0) := by
        have hsum : bOf (rOf m0) + 1 + fm m0 = v0 (rOf m0) := by
          have := hb_lt (rOf m0)
          have hfe : fm m0 = v0 (rOf m0) - 1 - bOf (rOf m0) := if_pos rfl
          omega
        rw [hf (fm m0) le_rfl, hsum]; exact hprev_per _
      refine ⟨by simpa [hom_0] using hf, fun t => ?_⟩
      induction t with
      | zero =>
        intro _; simp only [hom_0, add_zero, tsub_zero]
        have hpr : (btPrev T)^[v1 (rOf m0)] (dOf (rOf m0)).symm = (dOf (rOf m0)).symm :=
          hprev_per (dOf (rOf m0)).symm
        exact hmid.trans (congrArg SimpleGraph.Dart.symm hpr.symm)
      | succ t ih =>
        intro ht; change t + 1 ≤ tm m0 at ht
        have htm0 : tm ⟨0, hmv⟩ = tm m0 := rfl
        have hlt1 : omOff 0 + fm m0 + t < sΩ.2.length := by
          have h1 : omOff 1 = omOff 0 + fm m0 + tm m0 := hom_step m0
          have h2 : omOff 1 ≤ nΩ := hom_le 1 hmv
          change omOff 0 + fm m0 + t < nΩ; omega
        have hbt1 : sΩ.2[omOff 0 + fm m0 + t]'hlt1 = true := (hbsΩ_blk m0).2 t (by omega)
        have hih1 : btDarts T sΩ.1 sΩ.2 (omOff 0 + fm m0 + t) = _ := ih (by omega)
        dsimp only [dsΩ]; rw [show omOff 0 + fm m0 + (t + 1) = (omOff 0 + fm m0 + t) + 1 by omega,
          hd_step sΩ.1 sΩ.2 _ hlt1, hbt1, hih1]
        have htl0 : tm m0 < v1 (rOf m0) := htm_lt m0
        have hsub0 : v1 (rOf m0) - t = (v1 (rOf m0) - (t + 1)) + 1 := by omega
        change btStep T (((btPrev T)^[v1 (rOf m0) - t] (dOf (rOf m0)).symm).symm) true =
          ((btPrev T)^[v1 (rOf m0) - (t + 1)] (dOf (rOf m0)).symm).symm
        rw [hsub0, Function.iterate_succ_apply']; simp [btStep, btNext_prev]
    | succ mv ih =>
      let mp : Fin k := ⟨mv, by omega⟩; let mc : Fin k := ⟨mv + 1, hmv⟩
      rcases ih (by omega) with ⟨_, iht⟩
      have hstart : dsΩ (omOff mc.1) = (btPrev T)^[bOf (rOf mc)] (dOf (rOf mc)) := by
        have h1 := iht (tm mp) le_rfl
        rw [show omOff mp.1 + fm mp + tm mp = omOff mc.1 from (hom_step mp).symm] at h1
        have htm_e : v1 (rOf mp) - tm mp = aOf (rOf mp) := by
          have := ha_lt (rOf mp)
          have hte : tm mp = v1 (rOf mp) - aOf (rOf mp) := if_neg (by dsimp [rOf, mp]; omega)
          omega
        rw [h1, htm_e, ← hds_t (rOf mp) _ le_rfl, ← hds_f (rOf mc) _ le_rfl]; congr 1
        have hst : btPkOff ps ((rOf mc).1 + 1) =
            btPkOff ps (rOf mc).1 + aOf (rOf mc) + bOf (rOf mc) :=
          (hpk_blk (rOf mc).1 (rOf mc).2).1
        have hrp : (rOf mp).1 = (rOf mc).1 + 1 := by dsimp [rOf, mp, mc]; omega
        dsimp only [topOf]; rw [hrp, hst]; omega
      have hf : ∀ t ≤ fm mc, dsΩ (omOff mc.1 + t) =
          (btPrev T)^[bOf (rOf mc) + t] (dOf (rOf mc)) := by
        intro t; induction t with
        | zero => intro _; simpa using hstart
        | succ t ihf =>
          intro ht
          have hlt0 : omOff mc.1 + t < sΩ.2.length := by
            have h1 : omOff (mv + 2) = omOff (mv + 1) + fm mc + tm mc := hom_step mc
            have h2 := hom_le (mv + 2) hmv; change omOff (mv + 1) + t < nΩ; omega
          have hbf0 : sΩ.2[omOff mc.1 + t]'hlt0 = false := (hbsΩ_blk mc).1 t (by omega)
          have hih0 : btDarts T sΩ.1 sΩ.2 (omOff mc.1 + t) = _ := ihf (by omega)
          dsimp only [dsΩ]; rw [show omOff mc.1 + (t + 1) = (omOff mc.1 + t) + 1 by omega,
            hd_step sΩ.1 sΩ.2 _ hlt0, hbf0, hih0,
            show bOf (rOf mc) + (t + 1) = (bOf (rOf mc) + t) + 1 by omega,
            Function.iterate_succ_apply']; rfl
      have hmid : dsΩ (omOff mc.1 + fm mc) = dOf (rOf mc) := by
        have hsum : bOf (rOf mc) + fm mc = v0 (rOf mc) := by
          have := hb_lt (rOf mc)
          have hfe : fm mc = v0 (rOf mc) - bOf (rOf mc) := if_neg (Nat.succ_ne_zero mv)
          omega
        rw [hf (fm mc) le_rfl, hsum]; exact hprev_per _
      refine ⟨by simpa [mc] using hf, fun t => ?_⟩
      induction t with
      | zero =>
        intro _; simp only [add_zero, tsub_zero]
        have hpr : (btPrev T)^[v1 (rOf mc)] (dOf (rOf mc)).symm = (dOf (rOf mc)).symm :=
          hprev_per (dOf (rOf mc)).symm
        exact hmid.trans (congrArg SimpleGraph.Dart.symm hpr.symm)
      | succ t ih2 =>
        intro ht; change t + 1 ≤ tm mc at ht
        have htmc : tm ⟨mv + 1, hmv⟩ = tm mc := rfl
        have hlt1 : omOff mc.1 + fm mc + t < sΩ.2.length := by
          have h1 : omOff (mv + 2) = omOff mc.1 + fm mc + tm mc := hom_step mc
          have h2 : omOff (mv + 2) ≤ nΩ := hom_le (mv + 2) hmv
          change omOff mc.1 + fm mc + t < nΩ; omega
        have hbt1 : sΩ.2[omOff mc.1 + fm mc + t]'hlt1 = true := (hbsΩ_blk mc).2 t (by omega)
        have hih1 : btDarts T sΩ.1 sΩ.2 (omOff mc.1 + fm mc + t) = _ := ih2 (by omega)
        dsimp only [dsΩ]
        rw [show omOff mc.1 + fm mc + (t + 1) = (omOff mc.1 + fm mc + t) + 1 by omega,
          hd_step sΩ.1 sΩ.2 _ hlt1, hbt1, hih1]
        have htl1 : tm mc < v1 (rOf mc) := htm_lt mc
        have hsub1 : v1 (rOf mc) - t = (v1 (rOf mc) - (t + 1)) + 1 := by omega
        change btStep T (((btPrev T)^[v1 (rOf mc) - t] (dOf (rOf mc)).symm).symm) true =
          ((btPrev T)^[v1 (rOf mc) - (t + 1)] (dOf (rOf mc)).symm).symm
        rw [hsub1, Function.iterate_succ_apply']; simp [btStep, btNext_prev]
  have hloc_idx : ∀ p < nΩ, ∃ m : Fin k, omOff m.1 ≤ p ∧ p < omOff (m.1 + 1) := fun p hp => by
    have : ∀ r ≤ k, p < omOff r → ∃ m : Fin k, omOff m.1 ≤ p ∧ p < omOff (m.1 + 1) := by
      intro r; induction r with
      | zero => intro _ h; simp [hom_0] at h
      | succ r ih =>
        intro hr hlt; by_cases hge : omOff r ≤ p
        · exact ⟨⟨r, hr⟩, hge, hlt⟩
        · exact ih (by omega) (by omega)
    exact this k le_rfl (by rwa [hom_tot])
  have hsΩ : btValid T sΩ :=
    btOmega_valid_of_blocks T sΩ ((btStep_spec T _ false).2.2.1.trans (hds_col n le_rfl))
      (fun m => dOf (rOf m)) fm tm omOff hom_step hom_tot hom_le hloc_idx
      (fun m hm => (hfm_pos m hm).1) (fun m hm => (htm_pos m hm).1) hfm_lt htm_lt hbsΩ_blk
      (fun m t ht => by change (dsΩ _).fst = _; rw [(hdsΩ_blk m).1 t ht, hpfst])
      (fun m t ht => by
        change (dsΩ _).snd = _; rw [(hdsΩ_blk m).2 t ht]; exact hpfst _ (dOf (rOf m)).symm)
  refine ⟨hsΩ, ?_⟩
  let _ := btStrModInst K T s hs; let _ := btStrMod_tower K T s hs
  let _ := btStrModInst K T sΩ hsΩ; let _ := btStrMod_tower K T sΩ hsΩ
  rcases btStrAct_gen K T s hs with ⟨hEs, hAfs, hAts, _⟩
  rcases btStrAct_gen K T sΩ hsΩ with ⟨hEΩ, hAfΩ, hAtΩ, hmkΩ⟩
  let Q := ∀ r : Fin k, btProj K T (jOf r)
  let topFin (r : Fin k) : Fin (s.2.length + 1) :=
    ⟨topOf r, by have h := htop_le r; change topOf r < n + 1; omega⟩
  let π : Q →ₗ[Alg] btStrSpace K s :=
    { toFun := fun y => ∑ r : Fin k,
        (y r).1 • (Pi.single (topFin r) (1 : K) : btStrSpace K s)
      map_add' := fun y₁ y₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ =>
          add_smul ((y₁ r).1 : Alg) ((y₂ r).1 : Alg)
            (Pi.single (topFin r) (1 : K) : btStrSpace K s)
      map_smul' := fun a y => by
        dsimp only [RingHom.id_apply]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ => mul_smul a (y r).1 _ }
  have hsoc_mem : ∀ r : Fin k,
      btSoc K T (jOf r) ∈ leftProjIdeal Alg (btE K T (jOf r)) := fun r =>
    ⟨btSoc K T (jOf r), (btBVec_mul_e K T (Sum.inr (Sum.inr (jOf r))) (jOf r)).1 rfl⟩
  have hcyc0 : ∀ x : T.tree.Dart, btCyc K T 0 x = btE K T (btDIdx T x) := fun x => by
    dsimp only [btCyc, brauerCyclePath, btE, btDIdx]; rw [Equiv.apply_symm_apply]
  have hcyc1 : ∀ x : T.tree.Dart, btCyc K T 1 x = btA K T x := fun x => by
    dsimp only [btCyc, brauerCyclePath]; rw [map_mul]
    exact (congrArg (btA K T x * ·) (hcyc0 (T.nextDart x))).trans (htgt x)
  have htgt_c : ∀ c (x : T.tree.Dart),
      btCyc K T c x * btE K T (btDIdx T ((T.nextDart)^[c] x)) = btCyc K T c x := by
    intro c; induction c with
    | zero => intro x; dsimp only [Function.iterate_zero, id_eq]; rw [hcyc0]; exact hidem _
    | succ c _ =>
      intro x; rw [hadd c 1 x, hcyc1, mul_assoc, Function.iterate_succ_apply', htgt]
  have hsrc_c : ∀ c (x : T.tree.Dart),
      btE K T (btDIdx T x) * btCyc K T c x = btCyc K T c x := by
    intro c; cases c with
    | zero => intro x; rw [hcyc0]; exact hidem _
    | succ c =>
      intro x; rw [Nat.add_comm c 1, hadd 1 c x, hcyc1, ← mul_assoc, hsrc]
  rcases btOmega_cyc_smul_top K T s hs htop_le hds_col hd_j hpk_t hpk_f hds_f hds_t with
    ⟨hcyc_s0, hcyc_s1⟩
  have hπ_surj : Function.Surjective π :=
    btOmega_pi_surj K T s hs hk_pos (btPkOff ps) hpk_tot rfl hpk_le aOf bOf
      (fun r => (hpk_blk r.1 r.2).1) jOf dOf htop_le
      (fun r c => (mem_leftProjIdeal_of_idem (hidem _) _).mpr (by
        have h0 := htgt_c c ((btPrev T)^[c] (dOf r).symm); rwa [hnx_pr, btDIdx_symm] at h0))
      (fun r c => (mem_leftProjIdeal_of_idem (hidem _) _).mpr (by
        have h0 := htgt_c c ((btPrev T)^[c] (dOf r)); rwa [hnx_pr] at h0))
      hcyc_s0 hcyc_s1 (π.restrictScalars K)
      (fun r z => by
        change (∑ r' : Fin k, ((Pi.single r z : Q) r').1 • _) = _
        rw [Finset.sum_eq_single r
          (fun r' _ hr' => by rw [Pi.single_eq_of_ne hr', ZeroMemClass.coe_zero, zero_smul])
          (fun hn => absurd (Finset.mem_univ r) hn), Pi.single_eq_same])
  let c0Of (m : Fin k) : ℕ := if m.1 = 0 then bOf (rOf m) + 1 else bOf (rOf m)
  let pVec (m : Fin k) (u : Fin (nΩ + 1)) : btProj K T (jOf (rOf m)) :=
    if u.1 < omOff m.1 then 0
    else if u.1 < omOff m.1 + fm m then
      let c := c0Of m + (u.1 - omOff m.1)
      ⟨btCyc K T c ((btPrev T)^[c] (dOf (rOf m))),
        (mem_leftProjIdeal_of_idem (hidem _) _).mpr (by
          have := htgt_c c ((btPrev T)^[c] (dOf (rOf m))); rwa [hnx_pr] at this)⟩
    else if u.1 = omOff m.1 + fm m then ⟨btSoc K T (jOf (rOf m)), hsoc_mem (rOf m)⟩
    else if u.1 ≤ omOff m.1 + fm m + tm m then
      let c := v1 (rOf m) - (u.1 - (omOff m.1 + fm m))
      ⟨btCyc K T c ((btPrev T)^[c] (dOf (rOf m)).symm),
        (mem_leftProjIdeal_of_idem (hidem _) _).mpr (by
          have := htgt_c c ((btPrev T)^[c] (dOf (rOf m)).symm); rwa [hnx_pr, btDIdx_symm] at this)⟩
    else 0
  have hιm : ∀ m : Fin k, ∃ f : btStrSpace K sΩ →ₗ[Alg] btProj K T (jOf (rOf m)),
      ∀ x, f x = ∑ u, x u • pVec m u := fun m => by
    let r := rOf m
    have hm_lt : m.1 < k := m.2
    have hc0_pos : 1 ≤ c0Of m := by
      dsimp only [c0Of]; by_cases h0 : m.1 = 0; · simp [h0]
      · rw [if_neg h0]; exact hpk_b1 r.1 (by change k - 1 - m.1 + 1 < k; omega)
    have hc0_sum : c0Of m + fm m = v0 r := by
      have hbl : bOf r < v0 r := hb_lt r
      change (if m.1 = 0 then bOf r + 1 else bOf r) +
        (if m.1 = 0 then v0 r - 1 - bOf r else v0 r - bOf r) = v0 r
      by_cases h0 : m.1 = 0 <;> simp only [h0, ↓reduceIte] <;> omega
    let fK : btStrSpace K sΩ →ₗ[K] btProj K T (jOf r) :=
      { toFun := fun x => ∑ u, x u • pVec m u
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
    have hEj : ∀ j u, btE K T j • pVec m u = if dsΩ u.1 = btD0s T j then pVec m u else 0 :=
      fun j u => Subtype.ext (by
        have hmul : ∀ c (x : T.tree.Dart),
            btE K T j * btCyc K T c x = if btDIdx T x = j then btCyc K T c x else 0 :=
          fun c x => by
            by_cases h : j = btDIdx T x
            · subst h; rw [if_pos rfl]; exact hsrc_c c x
            · rw [if_neg (Ne.symm h), ← hsrc_c c x, ← mul_assoc, horth _ _ h, zero_mul]
        have hiff : ∀ x : T.tree.Dart, btColor T x.fst = false →
            (btDIdx T x = j ↔ x = btD0s T j) := fun x hx =>
          ⟨fun h => h ▸ ((btDIdx_spec T x).2.2.2 hx).symm, fun h => h ▸ btDIdx_d0s T j⟩
        have hcol_u : btColor T (dsΩ u.1).fst = false := by
          have : ∀ q ≤ nΩ, btColor T (dsΩ q).fst = false := by
            intro q; induction q with
            | zero => intro _; simpa [dsΩ, btDarts] using hsΩ.1
            | succ q ih =>
              intro hq; dsimp only [dsΩ]
              rw [hd_step sΩ.1 sΩ.2 q (by change q < nΩ; omega), (btStep_spec T _ _).2.2.1]
              exact ih (by omega)
          exact this u.1 (by omega)
        have hite_eq : ∀ {P : Prop} [Decidable P] (a : Alg)
            (ha : a ∈ leftProjIdeal Alg (btE K T (jOf (rOf m)))),
            (P ↔ dsΩ u.1 = btD0s T j) →
            (if P then a else 0) =
              ((if dsΩ u.1 = btD0s T j then
                (⟨a, ha⟩ : btProj K T (jOf (rOf m))) else 0) :
                btProj K T (jOf (rOf m))).1 := by
          intro P _ a ha hP; by_cases h : dsΩ u.1 = btD0s T j
          · rw [if_pos (hP.mpr h), if_pos h]
          · rw [if_neg (mt hP.mp h), if_neg h]; rfl
        have hzero : (btE K T j • (0 : btProj K T (jOf r))).1 =
            ((if dsΩ u.1 = btD0s T j then (0 : btProj K T (jOf r)) else 0)).1 := by
          rw [smul_zero]; split_ifs <;> rfl
        dsimp only [pVec]
        by_cases g1 : u.1 < omOff m.1
        · simp only [if_pos g1]; exact hzero
        · simp only [if_neg g1]; by_cases g2 : u.1 < omOff m.1 + fm m
          · simp only [if_pos g2]
            have hdu : dsΩ u.1 = (btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf r) :=
              (congrArg dsΩ (show u.1 = omOff m.1 + (u.1 - omOff m.1) by omega)).trans
                ((hdsΩ_blk m).1 (u.1 - omOff m.1) (by omega))
            refine (hmul (c0Of m + (u.1 - omOff m.1)) _).trans (hite_eq _ _ ?_)
            rw [← hdu]; exact hiff _ hcol_u
          · simp only [if_neg g2]; by_cases g3 : u.1 = omOff m.1 + fm m
            · simp only [if_pos g3]
              have hdu : dsΩ u.1 = dOf r :=
                (congrArg dsΩ g3).trans (((hdsΩ_blk m).1 (fm m) le_rfl).trans
                  ((congrArg (fun n => (btPrev T)^[n] (dOf r)) hc0_sum).trans
                    (hprev_per (dOf r))))
              have h1 := hmul (T.valency (dOf r).fst) (dOf r)
              rw [hsoc (dOf r)] at h1
              refine h1.trans (hite_eq _ _ ?_)
              rw [← hdu]; exact hiff _ hcol_u
            · simp only [if_neg g3]; by_cases g4 : u.1 ≤ omOff m.1 + fm m + tm m
              · simp only [if_pos g4]
                have hdu : dsΩ u.1 =
                    ((btPrev T)^[v1 r - (u.1 - (omOff m.1 + fm m))] (dOf r).symm).symm :=
                  (congrArg dsΩ (show u.1 =
                    omOff m.1 + fm m + (u.1 - (omOff m.1 + fm m)) by omega)).trans
                    ((hdsΩ_blk m).2 (u.1 - (omOff m.1 + fm m)) (by omega))
                refine (hmul (v1 r - (u.1 - (omOff m.1 + fm m))) _).trans (hite_eq _ _ ?_)
                rw [← btDIdx_symm, ← hdu]; exact hiff _ hcol_u
              · simp only [if_neg g4]; exact hzero)
    have hAd : ∀ d u, btA K T d • pVec m u =
        if btColor T d.fst = false then
          if hu : omOff m.1 ≤ u.1 ∧ u.1 < omOff m.1 + fm m ∧ d = dsΩ (u.1 + 1) then
            pVec m ⟨u.1 + 1, by have := hom_step m; have := hom_le (m.1 + 1) m.2; omega⟩ else 0
        else
          if hu : omOff m.1 + fm m < u.1 ∧ u.1 ≤ omOff m.1 + fm m + tm m ∧
              d = (dsΩ (u.1 - 1)).symm then
            pVec m ⟨u.1 - 1, by omega⟩ else 0 := fun d u => Subtype.ext (by
      have hac' : ∀ c (x : T.tree.Dart), 1 ≤ c →
          btA K T d * btCyc K T c x =
            if d = btPrev T x then btCyc K T (c + 1) (btPrev T x) else 0 := fun c x hc => by
        by_cases hd : d = btPrev T x
        · subst hd; rw [if_pos rfl]
          have h1 := hadd 1 c (btPrev T x)
          rw [Nat.add_comm 1 c, hcyc1, Function.iterate_one, btNext_prev] at h1
          exact h1.symm
        · have hcx : btCyc K T c x = btA K T x * btCyc K T (c - 1) (T.nextDart x) := by
            have h1 := hadd 1 (c - 1) x
            rw [show 1 + (c - 1) = c by omega, hcyc1, Function.iterate_one] at h1; exact h1
          rw [if_neg hd, hcx, ← mul_assoc,
            horthA d x fun he => hd (by cases he; exact (btPrev_next T d).symm), zero_mul]
      have hc_dr : btColor T (dOf r).fst = false := hds_col (topOf r) (by have := htop_le r; omega)
      have hc_ds : btColor T (dOf r).symm.fst = true := by
        have := btColor_adj T (dOf r).adj; rwa [hc_dr] at this
      cases hcd : btColor T d.fst
      · simp only [↓reduceIte]
        by_cases hu : omOff m.1 ≤ u.1 ∧ u.1 < omOff m.1 + fm m
        · have hdu1 : dsΩ (u.1 + 1) =
              btPrev T ((btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf r)) := by
            have h1 := (congrArg dsΩ (show u.1 + 1 = omOff m.1 + (u.1 - omOff m.1 + 1) by
              omega)).trans ((hdsΩ_blk m).1 (u.1 - omOff m.1 + 1) (by omega))
            have he : (if m.1 = 0 then bOf (rOf m) + 1 else bOf (rOf m)) +
                (u.1 - omOff m.1 + 1) = (c0Of m + (u.1 - omOff m.1)) + 1 := by
              change c0Of m + (u.1 - omOff m.1 + 1) = _; omega
            rw [he, Function.iterate_succ_apply'] at h1; exact h1
          have hpv : (pVec m u).1 = btCyc K T (c0Of m + (u.1 - omOff m.1))
              ((btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf r)) := by
            dsimp [pVec]; rw [if_neg (by omega), if_pos hu.2]
          change btA K T d * (pVec m u).1 = _
          rw [hpv, hac' _ _ (by omega), ← hdu1]
          by_cases hdd : d = dsΩ (u.1 + 1)
          · rw [if_pos hdd, dif_pos ⟨hu.1, hu.2, hdd⟩]
            have hnl : ¬ u.1 + 1 < omOff m.1 := by omega
            by_cases hlt2 : u.1 + 1 < omOff m.1 + fm m
            · have hp2 : (pVec m ⟨u.1 + 1, by
                  have := hom_step m; have := hom_le (m.1 + 1) m.2; omega⟩).1 =
                btCyc K T (c0Of m + (u.1 + 1 - omOff m.1))
                  ((btPrev T)^[c0Of m + (u.1 + 1 - omOff m.1)] (dOf r)) := by
                dsimp only [pVec]; rw [if_neg hnl, if_pos hlt2]
              rw [hp2, hdu1, ← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one]
              have he : c0Of m + (u.1 - omOff m.1) + 1 = c0Of m + (u.1 + 1 - omOff m.1) := by
                omega
              rw [he]
            · have heq2 : u.1 + 1 = omOff m.1 + fm m := by omega
              have hp2 : (pVec m ⟨u.1 + 1, by
                  have := hom_step m; have := hom_le (m.1 + 1) m.2; omega⟩).1 =
                btSoc K T (jOf r) := by
                dsimp only [pVec]; rw [if_neg hnl, if_neg hlt2, if_pos heq2]
              rw [hp2, hdu1, ← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one,
                show c0Of m + (u.1 - omOff m.1) + 1 = v0 r by omega]
              exact (congrArg (btCyc K T (v0 r)) (hprev_per (dOf r))).trans (hsoc (dOf r))
          · rw [if_neg hdd, dif_neg fun h => hdd h.2.2]; rfl
        · rw [dif_neg fun h => hu ⟨h.1, h.2.1⟩]; change btA K T d * (pVec m u).1 = 0
          dsimp only [pVec]; split_ifs with g1 g2 g3 g4
          · exact mul_zero _
          · exact absurd ⟨by omega, g2⟩ hu
          · exact (hAsoc _ d).1
          · rw [hac' _ _ (by have := htm_lt m; omega), if_neg fun hd => by
              have := congrArg (fun x => btColor T x.fst) hd
              have hpf : (btPrev T ((btPrev T)^[v1 (rOf m) - (u.1 - (omOff m.1 + fm m))]
                  (dOf (rOf m)).symm)).fst = (dOf r).symm.fst :=
                (hpfst 1 _).trans (hpfst _ _)
              rw [hcd, hpf, hc_ds] at this; cases this]
          · exact mul_zero _
      · simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hu : omOff m.1 + fm m < u.1 ∧ u.1 ≤ omOff m.1 + fm m + tm m
        · set c := v1 r - (u.1 - (omOff m.1 + fm m))
          have hdu1 : (dsΩ (u.1 - 1)).symm = btPrev T ((btPrev T)^[c] (dOf r).symm) := by
            have htl : tm m < v1 r := htm_lt m
            have h1 := (congrArg dsΩ (show u.1 - 1 =
              omOff m.1 + fm m + (u.1 - 1 - (omOff m.1 + fm m)) by omega)).trans
              ((hdsΩ_blk m).2 (u.1 - 1 - (omOff m.1 + fm m)) (by omega))
            rw [h1, SimpleGraph.Dart.symm_symm,
              show v1 (rOf m) - (u.1 - 1 - (omOff m.1 + fm m)) = c + 1 by
                change v1 r - _ = v1 r - _ + 1; omega, Function.iterate_succ_apply']
          have htl : tm m < v1 r := htm_lt m
          have hc1_le : 1 ≤ c := by dsimp only [c]; omega
          have hpv : (pVec m u).1 = btCyc K T c ((btPrev T)^[c] (dOf r).symm) := by
            dsimp [pVec]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hu.2]
          change btA K T d * (pVec m u).1 = _
          rw [hpv, hac' _ _ hc1_le, ← hdu1]
          by_cases hdd : d = (dsΩ (u.1 - 1)).symm
          · rw [if_pos hdd, dif_pos ⟨hu.1, hu.2, hdd⟩]
            have hn1 : ¬ u.1 - 1 < omOff m.1 := by omega
            have hn2 : ¬ u.1 - 1 < omOff m.1 + fm m := by omega
            by_cases he2 : u.1 - 1 = omOff m.1 + fm m
            · have hp2 : (pVec m ⟨u.1 - 1, by omega⟩).1 = btSoc K T (jOf r) := by
                dsimp only [pVec]; rw [if_neg hn1, if_neg hn2, if_pos he2]
              rw [hp2, hdu1, ← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one,
                show c + 1 = T.valency (dOf r).symm.fst by
                  change v1 r - _ + 1 = v1 r; omega,
                hprev_per, hsoc, btDIdx_symm]
            · have hle2 : u.1 - 1 ≤ omOff m.1 + fm m + tm m := by omega
              have hp2 : (pVec m ⟨u.1 - 1, by omega⟩).1 =
                  btCyc K T (v1 r - (u.1 - 1 - (omOff m.1 + fm m)))
                    ((btPrev T)^[v1 r - (u.1 - 1 - (omOff m.1 + fm m))] (dOf r).symm) := by
                dsimp only [pVec]; rw [if_neg hn1, if_neg hn2, if_neg he2, if_pos hle2]
              rw [hp2, hdu1, ← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one]
              have hec : c + 1 = v1 r - (u.1 - 1 - (omOff m.1 + fm m)) := by
                dsimp only [c]; omega
              rw [hec]
          · rw [if_neg hdd, dif_neg fun h => hdd h.2.2]; rfl
        · rw [dif_neg fun h => hu ⟨h.1, h.2.1⟩]; change btA K T d * (pVec m u).1 = 0
          dsimp only [pVec]; split_ifs with g1 g2 g3 g4
          · exact mul_zero _
          · rw [hac' _ _ (by omega), if_neg fun hd => by
              have := congrArg (fun x => btColor T x.fst) hd
              have hpf : (btPrev T ((btPrev T)^[c0Of m + (u.1 - omOff m.1)]
                  (dOf (rOf m)))).fst = (dOf r).fst :=
                (hpfst 1 _).trans (hpfst _ _)
              rw [hcd, hpf, hc_dr] at this; cases this]
          · exact (hAsoc _ d).1
          · exact absurd ⟨by omega, g4⟩ hu
          · exact mul_zero _)
    rcases hmkΩ fK ⟨fun j x => by
        dsimp [fK]; simp only [Finset.smul_sum, smul_comm (btE K T j), hEj, hEΩ]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp,
      fun d x => by
        have hbas : ∀ u : Fin (nΩ + 1),
            fK (btA K T d • Pi.single u 1) = btA K T d • pVec m u := fun u => by
          rw [hAd d u]; cases hcd : btColor T d.fst
          · simp only [↓reduceIte]; dsimp [fK]
            by_cases hu : omOff m.1 ≤ u.1 ∧ u.1 < omOff m.1 + fm m ∧ d = dsΩ (u.1 + 1)
            · rw [dif_pos hu]
              have hu1_lt : u.1 + 1 < nΩ + 1 := by
                have := hom_step m; have := hom_le (m.1 + 1) m.2; omega
              rw [Finset.sum_eq_single (⟨u.1 + 1, hu1_lt⟩ : Fin (nΩ + 1)) (fun q _ hq => by
                rw [hAfΩ d _ q hcd]; split_ifs with g1 g2
                · rw [Pi.single_eq_of_ne (fun he => hq (Fin.ext (by
                    have hqv : q.1 - 1 = u.1 := congrArg Fin.val he
                    change q.1 = u.1 + 1; omega))), zero_smul]
                · exact zero_smul _ _
                · exact zero_smul _ _) (by simp)]
              rw [hAfΩ d _ _ hcd, dif_pos (Nat.succ_pos _)]
              rw [if_pos ⟨(getElem_congr_idx (by dsimp only; omega)).trans
                  ((hbsΩ_blk m).1 (u.1 - omOff m.1) (by omega)), hu.2.2⟩,
                show (⟨u.1 + 1 - 1, _⟩ : Fin (nΩ + 1)) = u from Fin.ext (Nat.add_sub_cancel _ _),
                Pi.single_eq_same, one_smul]
            · rw [dif_neg hu]; refine Finset.sum_eq_zero fun q _ => ?_
              rw [hAfΩ d _ q hcd]; split_ifs with g1 g2
              · by_cases hqu : q.1 - 1 = u.1
                · have huf : sΩ.2[u.1]'(by omega) = false := by simpa [hqu] using g2.1
                  by_cases h1 : u.1 < omOff m.1
                  · by_cases he : u.1 + 1 = omOff m.1
                    · have hmp : 0 < m.1 := by
                        rcases Nat.eq_zero_or_pos m.1 with h0 | hp
                        · simp [h0, hom_0] at he
                        · exact hp
                      let mp : Fin k := ⟨m.1 - 1, by omega⟩
                      have ht1 := (htm_pos mp (by dsimp [mp]; omega)).1
                      have ht := (hbsΩ_blk mp).2 (tm mp - 1) (by omega)
                      have hidx : omOff mp.1 + fm mp + (tm mp - 1) = u.1 := by
                        have := hom_step mp
                        rw [show mp.1 + 1 = m.1 by dsimp [mp]; omega] at this; omega
                      exact absurd (huf.symm.trans ((getElem_congr_idx hidx.symm).trans ht))
                        Bool.false_ne_true
                    · dsimp [pVec]; rw [if_pos (by omega), smul_zero]
                  · have hge2 : omOff m.1 + fm m ≤ u.1 := by
                      by_contra hlt2; exact hu ⟨by omega, by omega,
                        by simpa [show u.1 + 1 = q.1 by omega] using g2.2⟩
                    dsimp [pVec]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                    by_cases h4 : q.1 ≤ omOff m.1 + fm m + tm m
                    · exfalso; have ht := (hbsΩ_blk m).2 (u.1 - (omOff m.1 + fm m)) (by omega)
                      exact Bool.false_ne_true (huf.symm.trans (by convert ht using 2; omega))
                    · rw [if_neg h4, smul_zero]
                · rw [Pi.single_eq_of_ne fun he => hqu (congrArg Fin.val he), zero_smul]
              · exact zero_smul _ _
              · exact zero_smul _ _
          · simp only [Bool.true_eq_false, ↓reduceIte]; dsimp [fK]
            by_cases hu : omOff m.1 + fm m < u.1 ∧ u.1 ≤ omOff m.1 + fm m + tm m ∧
                d = (dsΩ (u.1 - 1)).symm
            · rw [dif_pos hu]
              have hu1_lt : u.1 - 1 < nΩ + 1 := by have : u.1 < nΩ + 1 := u.2; omega
              rw [Finset.sum_eq_single (⟨u.1 - 1, hu1_lt⟩ : Fin (nΩ + 1)) (fun q _ hq => by
                rw [hAtΩ d _ q hcd]; split_ifs with g1 g2
                · rw [Pi.single_eq_of_ne (fun he => hq (Fin.ext (by
                    have hqv : q.1 + 1 = u.1 := congrArg Fin.val he
                    change q.1 = u.1 - 1; omega))), zero_smul]
                · exact zero_smul _ _
                · exact zero_smul _ _) (by simp)]
              rw [hAtΩ d _ _ hcd, dif_pos (by
                dsimp; have := hom_step m; have := hom_le (m.1 + 1) m.2; omega)]; dsimp only
              rw [if_pos ⟨(getElem_congr_idx (by omega)).trans
                  ((hbsΩ_blk m).2 (u.1 - 1 - (omOff m.1 + fm m)) (by omega)), hu.2.2⟩,
                show (⟨u.1 - 1 + 1, _⟩ : Fin _) = u from Fin.ext (by dsimp; omega),
                Pi.single_eq_same, one_smul]
            · rw [dif_neg hu]; refine Finset.sum_eq_zero fun q _ => ?_
              rw [hAtΩ d _ q hcd]; split_ifs with g1 g2
              · by_cases hqu : q.1 + 1 = u.1
                · by_cases hhi : omOff m.1 + fm m + tm m < u.1
                  · by_cases he : q.1 = omOff m.1 + fm m + tm m
                    · have hmk : m.1 + 1 < k := Classical.byContradiction fun hge => by
                        have : omOff m.1 + fm m + tm m = nΩ :=
                          (hom_step m).symm.trans
                            ((congrArg omOff (show m.1 + 1 = k by omega)).trans hom_tot)
                        omega
                      let m1 : Fin k := ⟨m.1 + 1, hmk⟩
                      have hf := (hbsΩ_blk m1).1 0 (hfm_pos m1 (Nat.succ_pos _)).1
                      simp only [m1, add_zero, hom_step m, ← he] at hf
                      exact absurd (hf.symm.trans g2.1) Bool.false_ne_true
                    · dsimp [pVec]
                      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg (by omega), smul_zero]
                  · have hle2 : u.1 ≤ omOff m.1 + fm m := Classical.byContradiction fun hgt =>
                      hu ⟨by omega, by omega,
                        by simpa [show u.1 - 1 = q.1 by omega] using g2.2⟩
                    by_cases hlt1 : q.1 < omOff m.1
                    · dsimp [pVec]; rw [if_pos hlt1, smul_zero]
                    · exfalso; have hf := (hbsΩ_blk m).1 (q.1 - omOff m.1) (by omega)
                      exact Bool.false_ne_true
                        ((by convert hf using 2; omega : sΩ.2[q.1]'g1 = false).symm.trans g2.1)
                · rw [Pi.single_eq_of_ne fun he => hqu (congrArg Fin.val he), zero_smul]
              · exact zero_smul _ _
              · exact zero_smul _ _
        have hx : x = ∑ u, x u • Pi.single u (1 : K) := by ext u; simp [Pi.single_apply]
        conv_lhs => rw [hx]
        simp only [Finset.smul_sum, map_sum, LinearMap.map_smul_of_tower,
          smul_comm (btA K T d), hbas]
        dsimp [fK]; simp [Finset.smul_sum, smul_comm (btA K T d)]⟩ with ⟨f, hf⟩
    exact ⟨f, hf⟩
  choose ιm hιm_eq using hιm
  let mOf (r : Fin k) : Fin k := ⟨k - 1 - r.1, by omega⟩
  have hrm : ∀ r : Fin k, rOf (mOf r) = r := fun r => Fin.ext (by dsimp [rOf, mOf]; omega)
  let ι : btStrSpace K sΩ →ₗ[Alg] Q :=
    { toFun := fun x r => ((-1 : K) ^ (mOf r).1) • (hrm r ▸ ιm (mOf r) x)
      map_add' := fun x₁ x₂ => funext fun r => by
        have hc : ∀ (r' : Fin k) (he : r' = r) (z₁ z₂ : btProj K T (jOf r')),
            (he ▸ (z₁ + z₂) : btProj K T (jOf r)) = (he ▸ z₁) + (he ▸ z₂) := by
          rintro _ rfl _ _; rfl
        simp only [map_add, hc, smul_add]; rfl
      map_smul' := fun b x => funext fun r => by
        have hc : ∀ (r' : Fin k) (he : r' = r) (z : btProj K T (jOf r')),
            (he ▸ (b • z) : btProj K T (jOf r)) = b • (he ▸ z) := by rintro _ rfl _; rfl
        simp only [RingHom.id_apply, (ιm (mOf r)).map_smul, hc,
          smul_comm ((-1 : K) ^ _)]; rfl }
  have hι_val : ∀ (x : btStrSpace K sΩ) (r : Fin k),
      (ι x r).1 = (-1 : K) ^ (mOf r).1 • (∑ u, x u • (pVec (mOf r) u).1) := fun x r => by
    have hc : ∀ (r' : Fin k) (he : r' = r) (z : btProj K T (jOf r')),
        (he ▸ z : btProj K T (jOf r)).1 = z.1 := by rintro _ rfl _; rfl
    change ((-1 : K) ^ (mOf r).1 • (hrm r ▸ ιm (mOf r) x : btProj K T (jOf r))).1 = _
    rw [SetLike.val_smul_of_tower, hc, hιm_eq, AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul_of_tower]
  have hπ_def : ∀ q : Q, π q =
      ∑ r : Fin k, (q r).1 • (Pi.single (topFin r) (1 : K) : btStrSpace K s) := fun _ => rfl
  have hpVec_def : ∀ (m : Fin k) (u : Fin (nΩ + 1)), (pVec m u).1 =
      if u.1 < omOff m.1 then 0
      else if u.1 < omOff m.1 + fm m then
        btCyc K T (c0Of m + (u.1 - omOff m.1))
          ((btPrev T)^[c0Of m + (u.1 - omOff m.1)] (dOf (rOf m)))
      else if u.1 = omOff m.1 + fm m then btSoc K T (jOf (rOf m))
      else if u.1 ≤ omOff m.1 + fm m + tm m then
        btCyc K T (T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m)))
          ((btPrev T)^[T.valency (dOf (rOf m)).snd - (u.1 - (omOff m.1 + fm m))]
            (dOf (rOf m)).symm)
      else 0 := fun m u => by dsimp only [pVec]; split_ifs <;> rfl
  have hc0_def : ∀ m : Fin k, c0Of m = if m.1 = 0 then bOf (rOf m) + 1 else bOf (rOf m) :=
    fun _ => rfl
  clear_value ι π pVec c0Of
  clear hιm_eq ιm hpk_t hpk_f
  have hstep_r : ∀ m : Fin k, 0 < m.1 →
      let mp : Fin k := ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
      topOf (rOf mp) - aOf (rOf mp) = topOf (rOf m) + bOf (rOf m) := fun m _ => by
    let mp : Fin k := ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
    have hmlt : m.1 < k := m.2
    have hst : btPkOff ps ((rOf m).1 + 1) = topOf (rOf m) + bOf (rOf m) :=
      (hpk_blk (rOf m).1 (rOf m).2).1
    have hrp : (rOf mp).1 = (rOf m).1 + 1 := by
      change k - 1 - (m.1 - 1) = k - 1 - m.1 + 1; omega
    exact ((Nat.add_sub_cancel _ _).trans (congrArg (btPkOff ps) hrp)).trans hst
  have hsoc_r : ∀ r : Fin k, btSoc K T (jOf r) =
      btCyc K T (v0 r) ((btPrev T)^[v0 r] (dOf r)) := fun r => by
    have h0 : btDIdx T (dOf r) = jOf r := by rw [← hd_j r]; exact btDIdx_d0s T (jOf r)
    exact (h0 ▸ (hsoc (dOf r)).symm).trans
      (congrArg (btCyc K T (v0 r)) (hprev_per (dOf r)).symm)
  have hterm_all : ∀ (m : Fin k) (u : Fin (nΩ + 1)),
      (pVec m u).1 • (Pi.single (topFin (rOf m)) (1 : K) : btStrSpace K s) =
        if 0 < m.1 ∧ u.1 = omOff m.1 then
          Pi.single ⟨topOf (rOf m) + bOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
        else if m.1 + 1 < k ∧ u.1 = omOff m.1 + fm m + tm m then
          Pi.single ⟨topOf (rOf m) - aOf (rOf m), by have := htop_le (rOf m); omega⟩ 1
        else 0 := fun m u =>
    btOmega_pVec_smul_top K T s hs rOf jOf dOf aOf bOf topOf fm tm c0Of omOff
      (fun r => ⟨Nat.le_add_left _ _, htop_le r⟩) ha_lt hb_lt
      (fun m' hp => (hfm_pos m' hp).1) (fun m' hm => (htm_pos m' hm).1)
      (fun _ => rfl) hc0_def hsoc_r
      hcyc_s0 hcyc_s1 (fun m' q => (pVec m' q).1) hpVec_def u m
  have hrm_inv : ∀ m : Fin k, mOf (rOf m) = m :=
    fun m => Fin.ext (by dsimp only [mOf, rOf]; omega)
  have hπι : ∀ x, π (ι x) = 0 :=
    btPi_linear_eq_zero K ((π.comp ι).restrictScalars K) fun u => by
      change π (ι (Pi.single u (1 : K))) = 0
      rw [hπ_def]
      refine (Finset.sum_congr rfl fun r _ => by
        rw [hι_val, Finset.sum_eq_single u
          (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
          (fun hn => absurd (Finset.mem_univ u) hn),
          Pi.single_eq_same, one_smul, smul_assoc]
        exact congrArg (((-1 : K) ^ (mOf r).1) • ·)
          (congrArg ((pVec (mOf r) u).1 • ·)
            (congrArg (fun idx => (Pi.single (topFin idx) (1 : K) : btStrSpace K s))
              (hrm r).symm))).trans
        (btOmega_pi_iota_zero K rOf mOf hrm hrm_inv
          aOf bOf topOf fm tm omOff htop_le hstep_r
          hom_step hom_mono (fun m hmk => (htm_pos m hmk).1)
          (fun m q => (pVec m q).1 • (Pi.single (topFin (rOf m)) (1 : K) : btStrSpace K s))
          hterm_all u)
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    exact btOmega_pVec_linIndep K T hk_pos rOf mOf
      (fun m => Fin.ext (by dsimp only [mOf, rOf]; omega))
      jOf dOf fm tm c0Of omOff hom_tot hom_step hom_le hloc_idx
      (fun m => by
        rw [hc0_def]; by_cases h0 : m.1 = 0; · simp [h0]
        · have : m.1 < k := m.2
          rw [if_neg h0]; exact hpk_b1 (rOf m).1 (by change k - 1 - m.1 + 1 < k; omega))
      (fun m => by
        have h1 : bOf (rOf m) < T.valency (dOf (rOf m)).fst := hb_lt (rOf m)
        rw [hc0_def]; dsimp only [fm, v0]
        by_cases h0 : m.1 = 0 <;> simp only [h0, ↓reduceIte] <;> omega)
      (fun m => htm_lt m)
      pVec hpVec_def ι (fun r => by rw [map_zero]; rfl) hι_val x
      (by rw [LinearMap.mem_ker.mp hx, map_zero])
  have hQ_dim : Module.finrank K Q = ∑ r : Fin k, (v0 r + v1 r) := by
    rw [Module.finrank_pi_fintype]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [(btProj_spec K T).1 (jOf r), hd_j r]; rfl
  refine ⟨k, jOf, ι, π, hι_inj, hπ_surj,
    btExact_of_finrank K Alg ι π hι_inj hπ_surj hπι ?_⟩
  rw [hQ_dim, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
  have hsum_Ω : sΩ.2.length = ∑ m : Fin k, (fm m + tm m) := by
    change nΩ = _; rw [← hom_tot]; dsimp only [omOff]
    rw [List.take_of_length_le (by simp), ← Fin.sum_univ_def]
  have hsum_s : s.2.length = ∑ r : Fin k, (aOf r + bOf r) := by
    rw [← hpk_tot]; dsimp only [btPkOff]; rw [List.take_of_length_le le_rfl]
    have hps_e : ps = (List.finRange k).map (fun r : Fin k => ps[r.1]'r.2) :=
      List.ext_getElem (by simp [k]) fun i _ _ => by simp
    change (ps.map (fun p => p.1 + p.2)).sum = _
    rw [hps_e, List.map_map, ← Fin.sum_univ_def]; rfl
  let eR : Fin k ≃ Fin k := { toFun := rOf, invFun := mOf, left_inv := hrm_inv, right_inv := hrm }
  have hsum_s' : s.2.length = ∑ m : Fin k, (aOf (rOf m) + bOf (rOf m)) := by
    rw [hsum_s, ← eR.sum_comp]; rfl
  have hsum_Q : (∑ r : Fin k, (v0 r + v1 r)) = ∑ m : Fin k, (v0 (rOf m) + v1 (rOf m)) := by
    rw [← eR.sum_comp]; rfl
  have hterm_eq : ∀ m : Fin k,
      (fm m + tm m) + (aOf (rOf m) + bOf (rOf m)) +
        ((if m.1 = 0 then 1 else 0) + (if m.1 = k - 1 then 1 else 0)) =
      v0 (rOf m) + v1 (rOf m) := fun m => by
    have _ : bOf (rOf m) < v0 (rOf m) := hb_lt (rOf m)
    have _ : aOf (rOf m) < v1 (rOf m) := ha_lt (rOf m)
    have _ : m.1 < k := m.2
    have hrmk : (rOf m).1 = 0 ↔ m.1 = k - 1 := by dsimp only [rOf]; omega
    dsimp only [fm, tm]
    by_cases h0 : m.1 = 0 <;> by_cases h1 : m.1 = k - 1
    · rw [if_pos h0, if_pos (hrmk.mpr h1), if_pos h0, if_pos h1]; omega
    · rw [if_pos h0, if_neg (mt hrmk.mp h1), if_pos h0, if_neg h1]; omega
    · rw [if_neg h0, if_pos (hrmk.mpr h1), if_neg h0, if_pos h1]; omega
    · rw [if_neg h0, if_neg (mt hrmk.mp h1), if_neg h0, if_neg h1]; omega
  have h1a : (∑ m : Fin k, if m.1 = 0 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hk_pos⟩ (fun m _ hm => if_neg fun h => hm (Fin.ext h))
      (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]
  have h1b : (∑ m : Fin k, if m.1 = k - 1 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
      (fun m _ hm => if_neg fun h => hm (Fin.ext h))
      (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]
  have htot : (∑ m : Fin k, ((fm m + tm m) + (aOf (rOf m) + bOf (rOf m)) +
        ((if m.1 = 0 then 1 else 0) + (if m.1 = k - 1 then 1 else 0)))) =
      ∑ m : Fin k, (v0 (rOf m) + v1 (rOf m)) :=
    Finset.sum_congr rfl fun m _ => hterm_eq m
  simp only [Finset.sum_add_distrib, h1a, h1b] at htot
  simp only [Finset.sum_add_distrib] at hsum_Ω hsum_s'
  change (s.2.length + 1) + (sΩ.2.length + 1) = _
  rw [hsum_Ω, hsum_s', hsum_Q, Finset.sum_add_distrib]; omega

/-- Exact Heller syzygy action on the stable tube:
`btOmega T (btW T i l) = btW T ((i + l) % e) (h - 1 - l)`, hence
`btOmega T (btOmega T (btW T (sh i) l)) = btW T i l` for every `(i, l)`. -/
lemma btOmega_btW (T : BrauerTree) :
    ∀ (i : Fin T.numEdges) (l : Fin (T.mult * T.numEdges)),
      btOmega T (btW T i l) =
        btW T ⟨(i.1 + l.1) % T.numEdges, Nat.mod_lt _ (btValency_spec T).1⟩
          ⟨T.mult * T.numEdges - 1 - l.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le l.1) l.2) Nat.one_pos)⟩ := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  let e := T.numEdges; let h := T.mult * e; have he : 0 < e := hval.1
  rcases btW_spec T with ⟨hh, hw_val, hw_ru, hw_top, hw_m0, hw_ld, _, _, _⟩
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, hd_rep⟩
  have hprev_per : ∀ d : T.tree.Dart, (btPrev T)^[T.valency d.fst] d = d := fun d =>
    (Function.Bijective.iterate (btNextEquiv T).bijective (T.valency d.fst)).1 (by
      change (T.nextDart)^[T.valency d.fst] _ = (T.nextDart)^[T.valency d.fst] d
      rw [(hval.2.2.2 d).1]
      have : ∀ r x, (T.nextDart)^[r] ((btPrev T)^[r] x) = x := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, btNext_prev]
      exact this _ d)
  have hpk_rep_f : ∀ c, btPeaks (List.replicate c false) = [(0, c)] := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => simp [List.replicate_succ, btPeaks, ih]
  have hpk_rep_t : ∀ c, btPeaks (List.replicate c true) = [(c, 0)] := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => simp [List.replicate_succ, btPeaks, ih]
  have hpk_tf_step : ∀ (x : Bool) (l : List (ℕ × ℕ)) (hl : 0 < l.length) (c : ℕ),
      let r1 :=
        let last := l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos)
        if last.2 = 0 then l.take (l.length - 1) ++ [(last.1 + 1, c)] else l ++ [(1, c)]
      let ps : List (ℕ × ℕ) := match x with
        | false => match l with
          | [] => [(0, 1)]
          | (0, b) :: t => (0, b + 1) :: t
          | (a + 1, b) :: t => (0, 1) :: (a + 1, b) :: t
        | true => match l with
          | [] => [(1, 0)]
          | (a, b) :: t => (a + 1, b) :: t
      have hps : 0 < ps.length := by
        cases x <;> (rcases l with _ | ⟨⟨_ | _, _⟩, _⟩ <;> simp [ps])
      (match x with
        | false => match r1 with
          | [] => [(0, 1)]
          | (0, b) :: t => (0, b + 1) :: t
          | (a + 1, b) :: t => (0, 1) :: (a + 1, b) :: t
        | true => match r1 with
          | [] => [(1, 0)]
          | (a, b) :: t => (a + 1, b) :: t) =
      (let last := ps[ps.length - 1]'(Nat.sub_lt hps Nat.one_pos)
       if last.2 = 0 then ps.take (ps.length - 1) ++ [(last.1 + 1, c)] else ps ++ [(1, c)]) := by
    have hct : ∀ (u q : ℕ × ℕ) (tl : List (ℕ × ℕ)),
        (u :: q :: tl).take (tl.length + 1) = u :: (q :: tl).take tl.length := fun _ _ _ => rfl
    rintro (false | true) (_ | ⟨⟨_ | a, b⟩, _ | ⟨q, tl⟩⟩) hl c
    · cases hl
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
        List.take_zero, List.nil_append]; by_cases hb : b = 0 <;> simp [hb]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases h2 : ((q :: tl)[tl.length]'(by simp)).2 = 0 <;> simp [h2]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
        List.take_zero, List.nil_append]; by_cases hb : b = 0 <;> simp [hb]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases h2 : ((q :: tl)[tl.length]'(by simp)).2 = 0 <;> simp [h2]
    · cases hl
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
        List.take_zero, List.nil_append]; by_cases hb : b = 0 <;> simp [hb]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases h2 : ((q :: tl)[tl.length]'(by simp)).2 = 0 <;> simp [h2]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
        List.take_zero, List.nil_append]; by_cases hb : b = 0 <;> simp [hb]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases h2 : ((q :: tl)[tl.length]'(by simp)).2 = 0 <;> simp [h2]
  have hpk_app_tf : ∀ (bs : List Bool) c,
      btPeaks (bs ++ true :: List.replicate c false) =
        let ps := btPeaks bs
        let last := ps[ps.length - 1]'(Nat.sub_lt (btPeaks_spec bs).1 Nat.one_pos)
        if last.2 = 0 then ps.take (ps.length - 1) ++ [(last.1 + 1, c)]
        else ps ++ [(1, c)] := by
    intro bs c; induction bs with
    | nil => simp [btPeaks, hpk_rep_f]
    | cons x xs ih =>
      let sfx : List Bool := true :: List.replicate c false
      cases x
      · have hst := hpk_tf_step false (btPeaks xs) (btPeaks_spec xs).1 c
        have hl : btPeaks (false :: (xs ++ sfx)) = match btPeaks (xs ++ sfx) with
            | [] => [(0, 1)] | (0, b) :: ps => (0, b + 1) :: ps
            | (a + 1, b) :: ps => (0, 1) :: (a + 1, b) :: ps := rfl
        rw [List.cons_append, hl, ih]
        exact hst.trans ((show ∀ (p₁ p₂ : List (ℕ × ℕ)) (h₁ : 0 < p₁.length)
              (h₂ : 0 < p₂.length), p₁ = p₂ →
              (let last := p₁[p₁.length - 1]'(Nat.sub_lt h₁ Nat.one_pos)
               if last.2 = 0 then p₁.take (p₁.length - 1) ++ [(last.1 + 1, c)]
               else p₁ ++ [(1, c)]) =
              (let last := p₂[p₂.length - 1]'(Nat.sub_lt h₂ Nat.one_pos)
               if last.2 = 0 then p₂.take (p₂.length - 1) ++ [(last.1 + 1, c)]
               else p₂ ++ [(1, c)])
            from by rintro _ _ _ _ rfl; rfl) _ (btPeaks (false :: xs))
          (by
            dsimp only; generalize (btPeaks_spec xs).1 = hl; revert hl
            rcases btPeaks xs with _ | ⟨⟨_ | a, b⟩, t⟩ <;> exact fun _ => Nat.succ_pos _)
          (btPeaks_spec (false :: xs)).1
          (by
            have hr : btPeaks (false :: xs) =
                match btPeaks xs with
                | [] => [(0, 1)]
                | (0, b) :: ps => (0, b + 1) :: ps
                | (a + 1, b) :: ps => (0, 1) :: (a + 1, b) :: ps := rfl
            rw [hr]; dsimp only
            generalize (btPeaks_spec xs).1 = hl
            revert hl; rcases btPeaks xs with _ | ⟨⟨_ | a, b⟩, t⟩ <;> exact fun _ => rfl))
      · have hst := hpk_tf_step true (btPeaks xs) (btPeaks_spec xs).1 c
        have hl : btPeaks (true :: (xs ++ sfx)) = match btPeaks (xs ++ sfx) with
            | [] => [(1, 0)] | (a, b) :: ps => (a + 1, b) :: ps := rfl
        rw [List.cons_append, hl, ih]
        exact hst.trans ((show ∀ (p₁ p₂ : List (ℕ × ℕ)) (h₁ : 0 < p₁.length)
              (h₂ : 0 < p₂.length), p₁ = p₂ →
              (let last := p₁[p₁.length - 1]'(Nat.sub_lt h₁ Nat.one_pos)
               if last.2 = 0 then p₁.take (p₁.length - 1) ++ [(last.1 + 1, c)]
               else p₁ ++ [(1, c)]) =
              (let last := p₂[p₂.length - 1]'(Nat.sub_lt h₂ Nat.one_pos)
               if last.2 = 0 then p₂.take (p₂.length - 1) ++ [(last.1 + 1, c)]
               else p₂ ++ [(1, c)])
            from by rintro _ _ _ _ rfl; rfl) _ (btPeaks (true :: xs))
          (by
            dsimp only; generalize (btPeaks_spec xs).1 = hl; revert hl
            rcases btPeaks xs with _ | ⟨⟨a, b⟩, t⟩ <;> exact fun _ => Nat.succ_pos _)
          (btPeaks_spec (true :: xs)).1
          (by
            have hr : btPeaks (true :: xs) =
                match btPeaks xs with
                | [] => [(1, 0)]
                | (a, b) :: ps => (a + 1, b) :: ps := rfl
            rw [hr]; dsimp only
            generalize (btPeaks_spec xs).1 = hl
            revert hl; rcases btPeaks xs with _ | ⟨⟨a, b⟩, t⟩ <;> exact fun _ => rfl))
  have hpk_ft_step : ∀ (x : Bool) (l : List (ℕ × ℕ)) (hl : 0 < l.length) (c : ℕ),
      let r1 :=
        let last := l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos)
        l.take (l.length - 1) ++ [(last.1, last.2 + 1)] ++ if c = 0 then [] else [(c, 0)]
      let ps : List (ℕ × ℕ) := match x with
        | false => match l with
          | [] => [(0, 1)]
          | (0, b) :: t => (0, b + 1) :: t
          | (a + 1, b) :: t => (0, 1) :: (a + 1, b) :: t
        | true => match l with
          | [] => [(1, 0)]
          | (a, b) :: t => (a + 1, b) :: t
      have hps : 0 < ps.length := by
        cases x <;> (rcases l with _ | ⟨⟨_ | _, _⟩, _⟩ <;> simp [ps])
      (match x with
        | false => match r1 with
          | [] => [(0, 1)]
          | (0, b) :: t => (0, b + 1) :: t
          | (a + 1, b) :: t => (0, 1) :: (a + 1, b) :: t
        | true => match r1 with
          | [] => [(1, 0)]
          | (a, b) :: t => (a + 1, b) :: t) =
      (let last := ps[ps.length - 1]'(Nat.sub_lt hps Nat.one_pos)
       ps.take (ps.length - 1) ++ [(last.1, last.2 + 1)] ++
         if c = 0 then [] else [(c, 0)]) := by
    have hct : ∀ (u q : ℕ × ℕ) (tl : List (ℕ × ℕ)),
        (u :: q :: tl).take (tl.length + 1) = u :: (q :: tl).take tl.length := fun _ _ _ => rfl
    rintro (false | true) (_ | ⟨⟨_ | a, b⟩, _ | ⟨q, tl⟩⟩) hl c
    · cases hl
    · by_cases hc : c = 0 <;> simp [hc]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases hc : c = 0 <;> simp [hc, List.append_assoc]
    · by_cases hc : c = 0 <;> simp [hc]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases hc : c = 0 <;> simp [hc, List.append_assoc]
    · cases hl
    · by_cases hc : c = 0 <;> simp [hc]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases hc : c = 0 <;> simp [hc, List.append_assoc]
    · by_cases hc : c = 0 <;> simp [hc]
    · dsimp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, hct]
      by_cases hc : c = 0 <;> simp [hc, List.append_assoc]
  have hpk_app_ft : ∀ (bs : List Bool) c,
      btPeaks (bs ++ false :: List.replicate c true) =
        let ps := btPeaks bs
        let last := ps[ps.length - 1]'(Nat.sub_lt (btPeaks_spec bs).1 Nat.one_pos)
        ps.take (ps.length - 1) ++ [(last.1, last.2 + 1)] ++
          if c = 0 then [] else [(c, 0)] := by
    intro bs c; induction bs with
    | nil =>
      cases c with
      | zero => rfl
      | succ c => simp [btPeaks, List.replicate_succ, hpk_rep_t]
    | cons x xs ih =>
      let sfx : List Bool := false :: List.replicate c true
      cases x
      · have hst := hpk_ft_step false (btPeaks xs) (btPeaks_spec xs).1 c
        have hl : btPeaks (false :: (xs ++ sfx)) = match btPeaks (xs ++ sfx) with
            | [] => [(0, 1)] | (0, b) :: ps => (0, b + 1) :: ps
            | (a + 1, b) :: ps => (0, 1) :: (a + 1, b) :: ps := rfl
        rw [List.cons_append, hl, ih]
        exact hst.trans ((show ∀ (p₁ p₂ : List (ℕ × ℕ)) (h₁ : 0 < p₁.length)
              (h₂ : 0 < p₂.length), p₁ = p₂ →
              (let last := p₁[p₁.length - 1]'(Nat.sub_lt h₁ Nat.one_pos)
               p₁.take (p₁.length - 1) ++ [(last.1, last.2 + 1)] ++
                 if c = 0 then [] else [(c, 0)]) =
              (let last := p₂[p₂.length - 1]'(Nat.sub_lt h₂ Nat.one_pos)
               p₂.take (p₂.length - 1) ++ [(last.1, last.2 + 1)] ++
                 if c = 0 then [] else [(c, 0)])
            from by rintro _ _ _ _ rfl; rfl) _ (btPeaks (false :: xs))
          (by
            dsimp only; generalize (btPeaks_spec xs).1 = hl; revert hl
            rcases btPeaks xs with _ | ⟨⟨_ | a, b⟩, t⟩ <;> exact fun _ => Nat.succ_pos _)
          (btPeaks_spec (false :: xs)).1
          (by
            have hr : btPeaks (false :: xs) =
                match btPeaks xs with
                | [] => [(0, 1)]
                | (0, b) :: ps => (0, b + 1) :: ps
                | (a + 1, b) :: ps => (0, 1) :: (a + 1, b) :: ps := rfl
            rw [hr]; dsimp only
            generalize (btPeaks_spec xs).1 = hl
            revert hl; rcases btPeaks xs with _ | ⟨⟨_ | a, b⟩, t⟩ <;> exact fun _ => rfl))
      · have hst := hpk_ft_step true (btPeaks xs) (btPeaks_spec xs).1 c
        have hl : btPeaks (true :: (xs ++ sfx)) = match btPeaks (xs ++ sfx) with
            | [] => [(1, 0)] | (a, b) :: ps => (a + 1, b) :: ps := rfl
        rw [List.cons_append, hl, ih]
        exact hst.trans ((show ∀ (p₁ p₂ : List (ℕ × ℕ)) (h₁ : 0 < p₁.length)
              (h₂ : 0 < p₂.length), p₁ = p₂ →
              (let last := p₁[p₁.length - 1]'(Nat.sub_lt h₁ Nat.one_pos)
               p₁.take (p₁.length - 1) ++ [(last.1, last.2 + 1)] ++
                 if c = 0 then [] else [(c, 0)]) =
              (let last := p₂[p₂.length - 1]'(Nat.sub_lt h₂ Nat.one_pos)
               p₂.take (p₂.length - 1) ++ [(last.1, last.2 + 1)] ++
                 if c = 0 then [] else [(c, 0)])
            from by rintro _ _ _ _ rfl; rfl) _ (btPeaks (true :: xs))
          (by
            dsimp only; generalize (btPeaks_spec xs).1 = hl; revert hl
            rcases btPeaks xs with _ | ⟨⟨a, b⟩, t⟩ <;> exact fun _ => Nat.succ_pos _)
          (btPeaks_spec (true :: xs)).1
          (by
            have hr : btPeaks (true :: xs) =
                match btPeaks xs with
                | [] => [(1, 0)]
                | (a, b) :: ps => (a + 1, b) :: ps := rfl
            rw [hr]; dsimp only
            generalize (btPeaks_spec xs).1 = hl
            revert hl; rcases btPeaks xs with _ | ⟨⟨a, b⟩, t⟩ <;> exact fun _ => rfl))
  have hpk_mono : ∀ (l : List (ℕ × ℕ)) a b, a ≤ b → btPkOff l a ≤ btPkOff l b :=
    fun l a b hab => by
      dsimp [btPkOff]; rw [show l.take b = l.take a ++ (l.drop a).take (b - a) by
        rw [← List.take_add, show a + (b - a) = b by omega]]; simp
  have hlead_f : ∀ c (tl : List Bool), (∀ h : 0 < tl.length, tl[0]'h = true) →
      btLeadRun false (List.replicate c false ++ tl) = c := fun c tl htl => by
    rcases btLeadRun_spec false (List.replicate c false ++ tl) with ⟨hle, hall, hnx, _⟩
    have hge : c ≤ btLeadRun false (List.replicate c false ++ tl) :=
      Classical.byContradiction fun hlt => by
        have ht := hnx (by simp; omega)
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at ht
        exact Bool.false_ne_true ht
    by_contra hne; have hf := hall c (by omega)
    rw [List.getElem_append_right (by simp)] at hf
    simp only [List.length_replicate, tsub_self] at hf
    exact Bool.false_ne_true (hf.symm.trans (htl (by simp at hle; omega)))
  have hfr : ∀ (M : ℕ) (hm : 0 < M) (fn : Fin M → List Bool),
      (List.finRange M).flatMap fn = fn ⟨0, hm⟩ ++
        (List.finRange (M - 1)).flatMap
          (fun i => fn ⟨i.1 + 1, Nat.succ_lt_of_lt_pred i.2⟩) := by
    rintro (_ | M) hm fn; · omega
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
  have hfl_eq : ∀ {m1 m2 : ℕ} (hm : m1 = m2) (f1 : Fin m1 → List Bool)
      (f2 : Fin m2 → List Bool),
      (∀ i (hi : i < m1), f1 ⟨i, hi⟩ = f2 ⟨i, hm ▸ hi⟩) →
      (List.finRange m1).flatMap f1 = (List.finRange m2).flatMap f2 := by
    rintro _ _ rfl f1 f2 hf; congr 1; funext i; exact hf i.1 i.2
  have hom_step : ∀ (s s' : BTStr T), btValid T s → btRightUp T s = some s' →
      btLeftDown T (btOmega T s) = some (btOmega T s') := fun s s' hs hru => by
    let n := s.2.length; let ds := btDarts T s.1 s.2
    let ps := btPeaks s.2; let k := ps.length
    rcases btPeaks_spec s.2 with ⟨hkp, _, _, _, hptot, hpblk⟩
    have hkp0 : 0 < k := hkp
    have hkm1 : k - 1 < (btPeaks s.2).length := Nat.sub_lt hkp Nat.one_pos
    let aL := (ps[k - 1]'hkm1).1; let bL := (ps[k - 1]'hkm1).2
    have haLd : (btPeaks s.2)[k - 1].1 = aL := rfl
    have hbLd : (btPeaks s.2)[k - 1].2 = bL := rfl
    let topL := btPkOff ps (k - 1) + aL; let dL := ds topL
    have htopL_end : topL + bL = n := by
      have h1 : btPkOff ps (k - 1 + 1) = btPkOff ps (k - 1) + aL + bL :=
        (hpblk (k - 1) hkm1).1
      rw [show k - 1 + 1 = k by omega, hptot] at h1; dsimp only [topL]; omega
    have hbL_lt : bL < T.valency dL.fst := by
      rcases Nat.eq_zero_or_pos bL with h0 | hp
      · rw [h0]; exact (hval.2.1 _).2.2
      · simpa [btRunVert] using hs.2 topL bL false hp (by omega) fun t ht =>
          ((hpblk (k - 1) hkm1).2.2 t ht).2
    have haL_lt : aL < T.valency dL.snd := by
      rcases Nat.eq_zero_or_pos aL with h0 | hp
      · rw [h0]; exact (hval.2.1 _).2.2
      · have hsnd : ∀ c ≤ aL, (ds (topL - c)).snd = dL.snd := by
          intro c; induction c with
          | zero => intro _; rfl
          | succ c ih =>
            intro hc; have hs0 := hd_step s.1 s.2 (topL - (c + 1)) (by omega)
            rw [show topL - (c + 1) + 1 = topL - c by dsimp [topL]; omega,
              show s.2[topL - (c + 1)]'(by omega) = true by
                exact (getElem_congr_idx (by
                  change btPkOff ps (k - 1) + aL - (c + 1) =
                    btPkOff ps (k - 1) + (aL - (c + 1)); omega)).trans
                  ((hpblk (k - 1) hkm1).2.1 (aL - (c + 1)) (by omega)).2] at hs0
            exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
        have hb := hs.2 (btPkOff ps (k - 1)) aL true hp (by dsimp [topL] at htopL_end; omega)
          fun t ht => ((hpblk (k - 1) hkm1).2.1 t ht).2
        have hs0 : (ds (btPkOff ps (k - 1))).snd = dL.snd :=
          (congrArg (fun z : T.tree.Dart => z.snd)
            (congrArg ds (by dsimp [topL]; omega))).trans (hsnd aL le_rfl)
        dsimp only [btRunVert] at hb; rw [if_pos rfl, hs0] at hb; exact hb
    have hdn : ds n = (btPrev T)^[bL] dL := by
      rw [← htopL_end]; have : ∀ c ≤ bL, ds (topL + c) = (btPrev T)^[c] dL := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih =>
          intro hc; dsimp only [ds]
          rw [show topL + (c + 1) = (topL + c) + 1 by omega,
            hd_step s.1 s.2 (topL + c) (by omega),
            ((hpblk (k - 1) hkm1).2.2 c (by omega)).2,
            show btDarts T s.1 s.2 (topL + c) = (btPrev T)^[c] dL from ih (by omega),
            Function.iterate_succ_apply']; rfl
      exact this bL le_rfl
    have hdΩ_fst : (btOmega T s).1.fst = dL.fst := by
      change (btPrev T (ds n)).fst = dL.fst; rw [hdn]
      have : ∀ c (x : T.tree.Dart), ((btPrev T)^[c] x).fst = x.fst := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ c ih => intro x; rw [Function.iterate_succ_apply']; exact ih x
      exact this _ dL
    let tlΩ : List Bool := (List.finRange (k - 1)).flatMap fun m =>
      let r := k - 2 - m.1; let ab := ps[r]'(by omega); let dr := ds (btPkOff ps r + ab.1)
      List.replicate (T.valency dr.fst - ab.2) false ++
        List.replicate (if r = 0 then T.valency dr.snd - 1 - ab.1
          else T.valency dr.snd - ab.1) true
    have hΩ_eq : (btOmega T s).2 = List.replicate (T.valency dL.fst - 1 - bL) false ++
        List.replicate (if k - 1 = 0 then T.valency dL.snd - 1 - aL
          else T.valency dL.snd - aL) true ++ tlΩ := by
      dsimp only [btOmega]; rw [hfr k hkp0, List.append_assoc, List.append_assoc]
      refine congrArg₂ (· ++ ·) (by simp only [Nat.sub_zero, ↓reduceIte]; rfl)
        (congrArg₂ (· ++ ·) (by simp only [Nat.sub_zero]; rfl) ?_)
      dsimp only [tlΩ]; refine hfl_eq rfl _ _ fun i hi => ?_
      have hm1 : (btPeaks s.2).length - 1 - (i + 1) = k - 2 - i := by change k - 1 - _ = _; omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hm1]; rfl
    let kt := btTailRun true s.2
    dsimp only [btRightUp] at hru
    by_cases hadd : kt + 1 < T.valency (ds n).snd
    · rw [if_pos hadd] at hru; injection hru with e; subst e
      let d₁ := btStep T (ds n) true; let w₀ := T.valency d₁.fst
      have hw₀ : 1 ≤ w₀ := (hval.2.1 d₁.fst).2.2
      let s' : BTStr T := (s.1, s.2 ++ true :: List.replicate (w₀ - 1) false)
      have hds'_lo : ∀ q ≤ n, btDarts T s'.1 s'.2 q = ds q := fun q hq => hd_ap1 s.1 s.2 _ q hq
      have hds'_n1 : btDarts T s'.1 s'.2 (n + 1) = d₁ := by
        rw [hd_step s'.1 s'.2 n (by simp [s', n]), hds'_lo n le_rfl,
          show s'.2[n]'(by simp [s', n]) = true by simp [s', n]]
      have hds'_end : btStep T (btDarts T s'.1 s'.2 s'.2.length) false = d₁ := by
        have h1 : btDarts T s'.1 s'.2 s'.2.length = (btPrev T)^[w₀ - 1] d₁ := by
          have hs'l : s'.2.length = (s.2 ++ [true]).length + (w₀ - 1) := by simp [s']; omega
          have hs'2 : s'.2 = (s.2 ++ [true]) ++ List.replicate (w₀ - 1) false := by simp [s']
          change btDarts T s.1 s'.2 s'.2.length = _
          rw [hs'l, hs'2,
            hd_ap2 s.1 (s.2 ++ [true]) (List.replicate (w₀ - 1) false) (w₀ - 1), hd_rep]
          have hd1' : btDarts T s.1 (s.2 ++ [true]) (s.2 ++ [true]).length = d₁ := by
            simp only [List.length_append, List.length_singleton]; rw [← hds'_n1]; symm
            simpa [s', List.append_assoc] using hd_ap1 s.1 (s.2 ++ [true])
              (List.replicate (w₀ - 1) false) (n + 1) (by simp [n])
          rw [hd1']; rfl
        rw [h1]; change btPrev T ((btPrev T)^[w₀ - 1] d₁) = d₁
        rw [← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one,
          show w₀ - 1 + 1 = T.valency d₁.fst by omega]
        exact hprev_per d₁
      have hpk' := hpk_app_tf s.2 (w₀ - 1)
      by_cases hb0 : bL = 0
      · have hkt_a : aL + 1 < T.valency dL.snd := by
          rw [hdn, hb0] at hadd; simp only [Function.iterate_zero, id_eq] at hadd
          have hge : aL ≤ kt := Classical.byContradiction fun hlt => by
            have ha_le : aL ≤ n := by dsimp [topL] at htopL_end; omega
            have hnx0 := (btLeadRun_spec true s.2.reverse).2.2.1
              (by rw [List.length_reverse]; change kt < n; omega)
            rw [List.getElem_reverse] at hnx0
            have htr : s.2[s.2.length - 1 - kt]'(by change n - 1 - kt < n; omega) = true :=
              (getElem_congr_idx (by
                change n - 1 - kt = btPkOff ps (k - 1) + (aL - 1 - kt)
                dsimp [topL] at htopL_end; omega)).trans
                ((hpblk (k - 1) hkm1).2.1 (aL - 1 - kt) (by omega)).2
            simp only [Bool.not_true] at hnx0
            exact Bool.false_ne_true (hnx0.symm.trans htr)
          omega
        set t0 := if k - 1 = 0 then T.valency dL.snd - 1 - aL else T.valency dL.snd - aL
        have ht0_pos : 0 < t0 := by dsimp [t0]; split_ifs <;> omega
        have hkf : btLeadRun false (btOmega T s).2 = T.valency dL.fst - 1 := by
          rw [hΩ_eq, hb0, tsub_zero, List.append_assoc]
          exact hlead_f _ _ fun _ => by
            rw [List.getElem_append_left (by rw [List.length_replicate]; exact ht0_pos)]; simp
        dsimp only [btLeftDown]; rw [hkf, hdΩ_fst,
          if_pos (by have := (hval.2.1 dL.fst).2.2; omega),
          if_neg (by rw [hΩ_eq, hb0, tsub_zero]; simp; omega)]
        congr 1; apply Prod.ext
        · have hdk : btDarts T (btOmega T s).1 (btOmega T s).2 (T.valency dL.fst - 1) = dL := by
            rw [hΩ_eq, hb0, tsub_zero, List.append_assoc,
              hd_ap1 _ (List.replicate (T.valency dL.fst - 1) false) _ _ (by simp), hd_rep,
              show (btOmega T s).1 = btPrev T dL by
                change btPrev T (ds n) = btPrev T dL; rw [hdn, hb0]; rfl]
            change (btPrev T)^[T.valency dL.fst - 1] (btPrev T dL) = dL
            rw [← Function.iterate_succ_apply (btPrev T), Nat.succ_eq_add_one,
              show T.valency dL.fst - 1 + 1 = T.valency dL.fst by
              have := (hval.2.1 dL.fst).2.2; omega]; exact hprev_per dL
          rw [hd_step _ _ _ (by rw [hΩ_eq, hb0, tsub_zero]; simp; omega), hdk,
            show (btOmega T s).2[T.valency dL.fst - 1]'(by
              rw [hΩ_eq, hb0, tsub_zero]; simp; omega) = true by
              simp only [hΩ_eq, hb0, tsub_zero, List.append_assoc]
              rw [List.getElem_append_right (by simp),
                List.getElem_append_left (by
                  simp only [List.length_replicate, tsub_self]; exact ht0_pos)]; simp]
          change btStep T dL true = btStep T (btDarts T s'.1 s'.2 s'.2.length) false
          rw [hds'_end]; dsimp [d₁]; rw [hdn, hb0]; rfl
        · have hdrop : (btOmega T s).2.drop (T.valency dL.fst - 1 + 1) =
              List.replicate (t0 - 1) true ++ tlΩ := by
            have hsp : List.replicate t0 true = [true] ++ List.replicate (t0 - 1) true := by
              conv_lhs => rw [show t0 = (t0 - 1) + 1 by omega, List.replicate_succ]
              rfl
            rw [hΩ_eq, hb0, tsub_zero, hsp,
              show List.replicate (T.valency dL.fst - 1) false ++
                  ([true] ++ List.replicate (t0 - 1) true) ++ tlΩ =
                (List.replicate (T.valency dL.fst - 1) false ++ [true]) ++
                  (List.replicate (t0 - 1) true ++ tlΩ) by simp]
            exact List.drop_left' (by simp)
          rw [hdrop]; change _ = (btOmega T s').2; dsimp only [btOmega]
          have hps' : btPeaks s'.2 = ps.take (k - 1) ++ [(aL + 1, w₀ - 1)] := by
            simpa [s', ps, k, aL, bL, hb0] using hpk'
          have hk' : (btPeaks s'.2).length = k := by
            rw [hps']; simp [List.length_take]; omega
          rw [hfr (btPeaks s'.2).length (by omega)]
          simp only [hk', Nat.sub_zero, ↓reduceIte, Nat.succ_ne_zero]
          have hlast' : (btPeaks s'.2)[k - 1]'(by omega) = (aL + 1, w₀ - 1) := by
            have hlt0 : (ps.take (k - 1)).length = k - 1 := by
              rw [List.length_take]; exact min_eq_left (Nat.sub_le k 1)
            simp only [hps']; rw [List.getElem_append_right (by rw [hlt0])]; simp [hlt0]
          have hoff' : ∀ r ≤ k - 1, btPkOff (btPeaks s'.2) r = btPkOff ps r := fun r hr => by
            dsimp [btPkOff]; rw [hps', List.take_append_of_le_length (by simp; omega),
              List.take_take, min_eq_left hr]
          have hd1_eq : btDarts T s'.1 s'.2 (btPkOff (btPeaks s'.2) (k - 1) + (aL + 1)) = d₁ := by
            rw [hoff' (k - 1) le_rfl, show btPkOff ps (k - 1) + (aL + 1) = n + 1 by
              dsimp [topL] at htopL_end; omega, hds'_n1]
          have hd1_snd : d₁.snd = dL.snd := by dsimp [d₁]; rw [hdn, hb0]; rfl
          have ht0' : (if k - 1 = 0 then T.valency d₁.snd - 1 - (aL + 1)
              else T.valency d₁.snd - (aL + 1)) = t0 - 1 := by
            rw [hd1_snd]; dsimp [t0]; split_ifs <;> omega
          simp only [hlast', hd1_eq,
            show T.valency d₁.fst - 1 - (w₀ - 1) = 0 by change w₀ - 1 - _ = 0; omega,
            ht0', List.replicate_zero, List.nil_append]
          congr 1; dsimp only [tlΩ]
          refine hfl_eq (congrArg (· - 1) hk'.symm) _ _ fun i hi => ?_
          have hget' : (btPeaks s'.2)[k - 2 - i]'(by omega) = ps[k - 2 - i]'(by omega) := by
            simp only [hps']; rw [List.getElem_append_left (by simp; omega)]
            exact List.getElem_take
          have hdr' : btDarts T s'.1 s'.2
              (btPkOff (btPeaks s'.2) (k - 2 - i) + (ps[k - 2 - i]'(by omega)).1) =
              ds (btPkOff ps (k - 2 - i) + (ps[k - 2 - i]'(by omega)).1) := by
            rw [hoff' _ (by omega)]; refine hds'_lo _ ?_
            have hst : btPkOff ps (k - 2 - i + 1) =
              btPkOff ps (k - 2 - i) + (ps[k - 2 - i]'(by omega)).1 +
                (ps[k - 2 - i]'(by omega)).2 := (hpblk (k - 2 - i) (by omega)).1
            have hmn : btPkOff ps (k - 2 - i + 1) ≤ n :=
              le_trans (hpk_mono ps (k - 2 - i + 1) k (by omega)) (le_of_eq hptot)
            omega
          simp [show k - 1 - (i + 1) = k - 2 - i by omega, hget', hdr']
      · have hkf : btLeadRun false (btOmega T s).2 = T.valency dL.fst - 1 - bL := by
          rw [hΩ_eq, List.append_assoc]; refine hlead_f _ _ fun hpos => ?_
          set t0 := if k - 1 = 0 then T.valency dL.snd - 1 - aL else T.valency dL.snd - aL
          by_cases ht0 : 0 < t0
          · rw [List.getElem_append_left (by rw [List.length_replicate]; exact ht0)]; simp
          · have hk1 : k = 1 := Classical.byContradiction fun hne => by
              have : 0 < t0 := by dsimp [t0]; rw [if_neg (by omega)]; omega
              omega
            have htl0 : tlΩ = [] :=
              (show ∀ (M : ℕ), M = 0 → ∀ fn : Fin M → List Bool,
                  (List.finRange M).flatMap fn = [] from by
                rintro _ rfl _; rfl) (k - 1) (by omega) _
            simp [show t0 = 0 by omega, htl0] at hpos
        dsimp only [btLeftDown]; rw [hkf, hdΩ_fst, if_neg (by omega)]; congr 1
        have hdp : btStepInv T (btOmega T s).1 false = ds n := (btStep_spec T (ds n) false).1
        let w₁ := T.valency (ds n).snd; have hw₁ : 1 ≤ w₁ := (hval.2.1 (ds n).snd).2.2
        apply Prod.ext
        · change _ = btStep T (btDarts T s'.1 s'.2 s'.2.length) false
          rw [hdp, hds'_end]; dsimp [d₁]
          have hper1 : (fun x => btStepInv T x true)^[w₁] (btStep T (ds n) true) =
              btStep T (ds n) true := by
            have hit : ∀ c (x : T.tree.Dart),
                (fun y => btStepInv T y true)^[c] x = ((btPrev T)^[c] x.symm).symm := by
              intro c; induction c with
              | zero => intro _; rfl
              | succ c ih =>
                intro x; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
            rw [hit, show w₁ = T.valency (btStep T (ds n) true).symm.fst from rfl, hprev_per]; rfl
          conv_rhs => rw [← hper1, show w₁ = (w₁ - 1) + 1 by omega, Function.iterate_succ_apply,
            (btStep_spec T (ds n) true).1]
        · have hps' : btPeaks s'.2 = ps ++ [(1, w₀ - 1)] := by
            simpa [s', ps, k, bL, hb0] using hpk'
          have hk' : (btPeaks s'.2).length = k + 1 := by simp [hps', k]
          simp only [hdp]
          have hfc : false :: List.replicate (T.valency dL.fst - 1 - bL) false =
              List.replicate (T.valency dL.fst - bL) false := by
            rw [show T.valency dL.fst - bL = (T.valency dL.fst - 1 - bL) + 1 by omega,
              List.replicate_succ]
          change List.replicate (w₁ - 1) true ++ false :: (btOmega T s).2 = (btOmega T s').2
          rw [hΩ_eq]; dsimp only [btOmega]; rw [hfr (btPeaks s'.2).length (by omega)]
          simp only [hk', Nat.add_sub_cancel, Nat.sub_zero, ↓reduceIte, Nat.succ_ne_zero]
          have hoff' : ∀ r ≤ k, btPkOff (btPeaks s'.2) r = btPkOff ps r := fun r hr => by
            dsimp [btPkOff]; rw [hps', List.take_append_of_le_length hr]
          have hd1_eq : btDarts T s'.1 s'.2 (btPkOff (btPeaks s'.2) k + 1) = d₁ := by
            rw [hoff' k le_rfl, hptot, hds'_n1]
          simp only [show (btPeaks s'.2)[k]'(by omega) = (1, w₀ - 1) by simp [hps', k],
            hd1_eq, show T.valency d₁.fst - 1 - (w₀ - 1) = 0 by change w₀ - 1 - _ = 0; omega,
            if_neg (Nat.ne_of_gt hkp0), show T.valency d₁.snd = w₁ from rfl,
            List.replicate_zero, List.nil_append]; congr 1
          rw [hfr ((btPeaks s'.2).length - 1) (by omega)]
          simp only [List.append_assoc]
          have hget' : ∀ r (hr : r < k), (btPeaks s'.2)[r]'(by omega) = ps[r]'hr := fun r hr => by
            simp only [hps']; exact List.getElem_append_left hr
          have hdr' : ∀ r (hr : r < k),
              btDarts T s'.1 s'.2 (btPkOff (btPeaks s'.2) r + (ps[r]'hr).1) =
                ds (btPkOff ps r + (ps[r]'hr).1) := fun r hr => by
            rw [hoff' r (le_of_lt hr)]; refine hds'_lo _ ?_
            have h1 : btPkOff ps (r + 1) = btPkOff ps r + (ps[r]'hr).1 + (ps[r]'hr).2 :=
              (hpblk r hr).1
            have h2 : btPkOff ps (r + 1) ≤ n := le_of_le_of_eq (hpk_mono ps (r + 1) k hr) hptot
            omega
          simp only [show k - (0 + 1) = k - 1 by omega,
            hget' (k - 1) (by omega), hdr' (k - 1) (by omega)]
          rw [← List.cons_append, hfc]
          refine congrArg₂ List.append rfl (congrArg₂ List.append rfl ?_)
          dsimp only [tlΩ]
          refine hfl_eq (by simp only [hk']; omega) _ _ fun i hi => ?_
          have hki : k - (i + 1 + 1) = k - 2 - i := by omega
          have hki' : (btPeaks s'.2).length - 1 - (i + 1 + 1) = k - 2 - i := by
            rw [hk']; omega
          simp only [hki,
            hget' (k - 2 - i) (by omega), hdr' (k - 2 - i) (by omega)]
    · rw [if_neg hadd] at hru
      have hkt_ne : kt ≠ n := fun h => by rw [if_pos h] at hru; cases hru
      rw [if_neg hkt_ne] at hru; injection hru with e; subst e
      rcases btLeadRun_spec true s.2.reverse with ⟨hkt_le, hkt_all, hkt_nx, _⟩
      have hkt_d : btLeadRun true s.2.reverse = kt := rfl
      have hkt_le' : kt ≤ n := by
        have h0 : btLeadRun true s.2.reverse ≤ s.2.length := by simpa using hkt_le
        exact h0
      have hkt_lt : kt < n := by omega
      have hkt_nx' : s.2.reverse[kt]'(by rw [List.length_reverse]; exact hkt_lt) = false := by
        have h0 := hkt_nx (by rw [hkt_d, List.length_reverse]; exact hkt_lt)
        simp only [Bool.not_true] at h0; exact h0
      let s' : BTStr T := (s.1, s.2.take (n - 1 - kt))
      have hln' : s'.2.length = n - 1 - kt := List.length_take_of_le (by omega)
      have hs_dec : s.2 = s'.2 ++ false :: List.replicate kt true :=
        List.ext_getElem (by
          rw [List.length_append, List.length_cons, List.length_replicate, hln']
          change n = _; omega) fun q _ _ => by
          by_cases hq1 : q < n - 1 - kt
          · rw [List.getElem_append_left (by rw [hln']; exact hq1)]; simp [s']
          · rw [List.getElem_append_right (by rw [hln']; omega)]; simp only [hln']
            by_cases hq2 : q = n - 1 - kt
            · subst hq2; simp only [tsub_self, List.getElem_cons_zero]
              have := hkt_nx'; rw [List.getElem_reverse] at this; simpa using this
            · simp only [show q - (n - 1 - kt) = (q - (n - kt)) + 1 by omega,
                List.getElem_cons_succ, List.getElem_replicate]
              have := hkt_all (n - 1 - q) (by change _ < kt; omega)
              rw [List.getElem_reverse] at this
              convert this using 2; change _ = n - 1 - (n - 1 - q); omega
      have hkt_val : kt + 1 = T.valency (ds n).snd := by
        rcases Nat.eq_zero_or_pos kt with _ | hp
        · have := (hval.2.1 (ds n).snd).2.2; omega
        · have hall_t : ∀ t (ht : t < kt), s.2[n - kt + t]'(by omega) = true := fun t ht => by
            have := hkt_all (kt - 1 - t) (by omega); rw [List.getElem_reverse] at this
            convert this using 2; change _ = n - 1 - _; omega
          have hsnd : ∀ c ≤ kt, (ds (n - c)).snd = (ds n).snd := by
            intro c; induction c with
            | zero => intro _; rfl
            | succ c ih =>
              intro hc; have hs0 := hd_step s.1 s.2 (n - (c + 1)) (by omega)
              rw [show n - (c + 1) + 1 = n - c by omega,
                show s.2[n - (c + 1)]'(by omega) = true by
                  convert hall_t (kt - (c + 1)) (by omega) using 2; omega] at hs0
              exact (congrArg (fun z : T.tree.Dart => z.snd) hs0).symm.trans (ih (by omega))
          have hb := hs.2 (n - kt) kt true hp (by omega) hall_t
          have hsn : (btDarts T s.1 s.2 (n - kt)).snd = (ds n).snd := hsnd kt le_rfl
          simp only [btRunVert, ↓reduceIte, hsn] at hb; omega
      let ps' := btPeaks s'.2; let k' := ps'.length
      rcases btPeaks_spec s'.2 with ⟨hkp', _, _, _, hptot', hpblk'⟩
      have hkp'0 : 0 < k' := hkp'
      have hk'm1 : k' - 1 < (btPeaks s'.2).length := Nat.sub_lt hkp' Nat.one_pos
      let aP := (ps'[k' - 1]'(by omega)).1; let bP := (ps'[k' - 1]'(by omega)).2
      have hps_eq : ps = ps'.take (k' - 1) ++ [(aP, bP + 1)] ++
          if kt = 0 then [] else [(kt, 0)] := by
        dsimp [ps]; conv_lhs => rw [hs_dec]; exact hpk_app_ft s'.2 kt
      have hds'_lo : ∀ q ≤ n - 1 - kt, btDarts T s'.1 s'.2 q = ds q := fun q hq => by
        dsimp [ds]; conv_rhs => rw [hs_dec]
        exact (hd_ap1 s.1 s'.2 _ q (by rw [hln']; exact hq)).symm
      by_cases hkt0 : kt = 0
      · have hps0 : ps = ps'.take (k' - 1) ++ [(aP, bP + 1)] := by simpa [hkt0] using hps_eq
        have hkk' : k = k' := by
          change ps.length = k'
          rw [hps0, List.length_append, List.length_take, min_eq_left (by omega)]; simp; omega
        have hlast : (aL, bL) = (aP, bP + 1) := by
          have hlt0 : (ps'.take (k' - 1)).length = k' - 1 := by
            rw [List.length_take]; exact min_eq_left (Nat.sub_le k' 1)
          have hg0 : (ps'.take (k' - 1) ++ [(aP, bP + 1)])[k' - 1]'(by simp [hlt0]) =
              (aP, bP + 1) := by
            rw [List.getElem_append_right (by rw [hlt0])]; simp [hlt0]
          dsimp only [aL, bL]; simp only [hps0, hkk', hg0]
        have haL : aL = aP := (Prod.mk.inj hlast).1
        have hbL : bL = bP + 1 := (Prod.mk.inj hlast).2
        have hkf : btLeadRun false (btOmega T s).2 = T.valency dL.fst - 1 - bL := by
          rw [hΩ_eq, List.append_assoc]; refine hlead_f _ _ fun hpos => ?_
          set t0 := if k - 1 = 0 then T.valency dL.snd - 1 - aL else T.valency dL.snd - aL
          by_cases ht0 : 0 < t0
          · rw [List.getElem_append_left (by rw [List.length_replicate]; exact ht0)]; simp
          · have hk1 : k = 1 := Classical.byContradiction fun hne => by
              have : 0 < t0 := by dsimp [t0]; rw [if_neg (by omega)]; omega
              omega
            have htl0 : tlΩ = [] :=
              (show ∀ (M : ℕ), M = 0 → ∀ fn : Fin M → List Bool,
                  (List.finRange M).flatMap fn = [] from by
                rintro _ rfl _; rfl) (k - 1) (by omega) _
            simp [show t0 = 0 by omega, htl0] at hpos
        dsimp only [btLeftDown]; rw [hkf, hdΩ_fst, if_neg (by omega)]
        have hdp0 : btStepInv T (btOmega T s).1 false = ds n := (btStep_spec T (ds n) false).1
        rw [hdp0, show T.valency (ds n).snd = 1 by omega]
        simp only [tsub_self, Function.iterate_zero, id_eq, List.replicate_zero, List.nil_append]
        congr 1; apply Prod.ext
        · change ds n = btStep T (btDarts T s'.1 s'.2 s'.2.length) false
          rw [hln', hds'_lo _ le_rfl]; simp only [hkt0, tsub_zero]
          have hs0 := hd_step s.1 s.2 (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega, show s.2[n - 1]'(by omega) = false from
            (getElem_congr_coll hs_dec).trans (by
              rw [List.getElem_append_right (by rw [hln']; simp [hkt0])]
              simp [hln', hkt0])] at hs0
          exact hs0
        · have hfc : false :: List.replicate (T.valency dL.fst - 1 - bL) false =
              List.replicate (T.valency dL.fst - 1 - bP) false := by
            rw [show T.valency dL.fst - 1 - bP = (T.valency dL.fst - 1 - bL) + 1 by omega,
              List.replicate_succ]
          change false :: (btOmega T s).2 = (btOmega T s').2
          rw [hΩ_eq]; simp only [List.append_assoc]
          dsimp only [btOmega]; rw [hfr (btPeaks s'.2).length (by omega)]
          have hk'e : (btPeaks s'.2).length = k := hkk'.symm
          simp only [hk'e, Nat.sub_zero, List.append_assoc,
            ↓reduceIte, Nat.succ_ne_zero, List.append_assoc]
          have hoff' : ∀ r ≤ k - 1, btPkOff ps r = btPkOff ps' r := fun r hr => by
            dsimp [btPkOff]; rw [hps0, List.take_append_of_le_length (by simp; omega),
              List.take_take, min_eq_left (by omega)]
          have hdL' : btDarts T s'.1 s'.2 (btPkOff ps' (k - 1) + aP) = dL := by
            rw [← hoff' (k - 1) le_rfl, ← haL]; exact hds'_lo topL (by omega)
          have hlast' : (btPeaks s'.2)[k - 1]'(by omega) = (aP, bP) := by
            change ps'[k - 1]'(by omega) = _; simp [hkk', aP, bP]
          simp only [hlast',
            show btPkOff (btPeaks s'.2) (k - 1) = btPkOff ps' (k - 1) from rfl, hdL', haL]
          rw [← List.cons_append, hfc]
          refine congrArg₂ List.append rfl (congrArg₂ List.append rfl ?_)
          dsimp only [tlΩ]
          refine hfl_eq (by simp only [hk'e]) _ _ fun i hi => ?_
          have hget' : ps'[k - 2 - i]'(by omega) = ps[k - 2 - i]'(by omega) := by
            simp only [hps0]; rw [List.getElem_append_left (by simp; omega)]
            exact List.getElem_take.symm
          have hdr' : btDarts T s'.1 s'.2
              (btPkOff ps' (k - 2 - i) + (ps'[k - 2 - i]'(by omega)).1) =
              ds (btPkOff ps (k - 2 - i) + (ps[k - 2 - i]'(by omega)).1) := by
            rw [hget', ← hoff' _ (by omega)]; refine hds'_lo _ ?_
            have hst : btPkOff ps (k - 2 - i + 1) =
              btPkOff ps (k - 2 - i) + (ps[k - 2 - i]'(by omega)).1 +
                (ps[k - 2 - i]'(by omega)).2 := (hpblk (k - 2 - i) (by omega)).1
            have hmn := hpk_mono ps (k - 2 - i + 1) (k - 1) (by omega)
            dsimp [topL] at htopL_end; omega
          rw [hget', ← hoff' _ (by omega)] at hdr'
          have hof0 : btPkOff (btPeaks s'.2) (k - 2 - i) = btPkOff ps (k - 2 - i) :=
            (hoff' (k - 2 - i) (by omega)).symm
          simp only [show k - 1 - (i + 1) = k - 2 - i by omega,
            show (btPeaks s'.2)[k - 2 - i]'(by omega) = ps'[k - 2 - i]'(by omega) from rfl,
            hget', hof0, hdr']
      · have hps1 : ps = ps'.take (k' - 1) ++ ([(aP, bP + 1)] ++ [(kt, 0)]) := by
          simpa [hkt0, List.append_assoc] using hps_eq
        have hkk' : k = k' + 1 := by
          change ps.length = k' + 1; rw [hps1]; simp [List.length_take]
          omega
        have hlast : (aL, bL) = (kt, 0) := by
          dsimp only [aL, bL]
          have hps1' : ps = (ps'.take (k' - 1) ++ [(aP, bP + 1)]) ++ [(kt, 0)] := by
            simpa only [List.append_assoc] using hps1
          have hlp : (ps'.take (k' - 1) ++ [(aP, bP + 1)]).length = k' := by
            simp [List.length_take]; omega
          simp only [hps1', hkk', add_tsub_cancel_right, hlp, le_refl,
            List.getElem_append_right, tsub_self, List.getElem_singleton]
        have haL : aL = kt := (Prod.mk.inj hlast).1
        have hbL : bL = 0 := (Prod.mk.inj hlast).2
        have hdL_n : dL = ds n := by rw [hdn, hbL]; rfl
        have ht0_1 : (if k - 1 = 0 then T.valency dL.snd - 1 - aL
            else T.valency dL.snd - aL) = 1 := by rw [if_neg (by omega), haL, hdL_n]; omega
        have hkf : btLeadRun false (btOmega T s).2 = T.valency dL.fst - 1 := by
          rw [hΩ_eq, hbL, tsub_zero, ht0_1, List.append_assoc]; exact hlead_f _ _ fun _ => rfl
        dsimp only [btLeftDown]; rw [hkf, hdΩ_fst,
          if_pos (by have := (hval.2.1 dL.fst).2.2; omega),
          if_neg (by rw [hΩ_eq, hbL, tsub_zero, ht0_1]; simp)]
        congr 1; apply Prod.ext
        · have hdk : btDarts T (btOmega T s).1 (btOmega T s).2 (T.valency dL.fst - 1) = dL := by
            rw [hΩ_eq, hbL, tsub_zero, List.append_assoc,
              hd_ap1 _ (List.replicate (T.valency dL.fst - 1) false) _ _ (by simp), hd_rep,
              show (btOmega T s).1 = btPrev T dL by dsimp [btOmega]; rw [hdL_n]; rfl]
            change (btPrev T)^[T.valency dL.fst - 1] (btPrev T dL) = dL
            rw [← Function.iterate_succ_apply (btPrev T), Nat.succ_eq_add_one,
              show T.valency dL.fst - 1 + 1 = T.valency dL.fst by
              have := (hval.2.1 dL.fst).2.2; omega]; exact hprev_per dL
          rw [hd_step _ _ _ (by rw [hΩ_eq, hbL, tsub_zero, ht0_1]; simp), hdk,
            show (btOmega T s).2[T.valency dL.fst - 1]'(by
              rw [hΩ_eq, hbL, tsub_zero, ht0_1]; simp) = true by
              simp only [hΩ_eq, hbL, tsub_zero, ht0_1, List.append_assoc]
              rw [List.getElem_append_right (by simp)]; simp]
          have hback : ∀ c ≤ kt, ds (n - c) = ((btPrev T)^[c] dL.symm).symm := by
            intro c; induction c with
            | zero => intro _; exact hdL_n.symm
            | succ c ih =>
              intro hc; have hs0 := hd_step s.1 s.2 (n - (c + 1)) (by omega)
              rw [show n - (c + 1) + 1 = n - c by omega,
                show s.2[n - (c + 1)]'(by omega) = true by
                  have := hkt_all c (by omega); rw [List.getElem_reverse] at this
                  exact (getElem_congr_idx (by change n - (c + 1) = n - 1 - c; omega)).trans
                    this,
                show btDarts T s.1 s.2 (n - c) = _ from ih (by omega)] at hs0
              have := congrArg (fun x => btStepInv T x true) hs0
              rw [(btStep_spec T _ true).1] at this
              simpa [btStepInv, Function.iterate_succ_apply'] using this.symm
          have hst1 : btStep T dL true = ds (n - kt) := by
            rw [hback kt le_rfl]; dsimp [btStep]; congr 1
            have hper := hprev_per dL.symm
            rw [show T.valency dL.symm.fst = kt + 1 by rw [hdL_n]; exact hkt_val.symm,
              Function.iterate_succ_apply'] at hper
            exact (congrArg T.nextDart hper.symm).trans (btNext_prev T _)
          rw [hst1]; change ds (n - kt) = btStep T (btDarts T s'.1 s'.2 s'.2.length) false
          rw [hln', hds'_lo _ le_rfl]
          have hs0 := hd_step s.1 s.2 (n - 1 - kt) (by omega)
          rw [show n - 1 - kt + 1 = n - kt by omega,
            show s.2[n - 1 - kt]'(by omega) = false from
              (getElem_congr_coll hs_dec).trans (by
                rw [List.getElem_append_right (by rw [hln'])]; simp [hln'])]
            at hs0
          exact hs0
        · have hdrop : (btOmega T s).2.drop (T.valency dL.fst - 1 + 1) = tlΩ := by
            rw [hΩ_eq, hbL, tsub_zero, ht0_1,
              show List.replicate (T.valency dL.fst - 1) false ++ List.replicate 1 true ++ tlΩ =
                (List.replicate (T.valency dL.fst - 1) false ++ [true]) ++ tlΩ by simp,
              List.drop_append_of_le_length (by simp)]; simp
          rw [hdrop]; dsimp only [tlΩ]; change _ = (btOmega T s').2; dsimp only [btOmega]
          have hoff' : ∀ r ≤ k' - 1, btPkOff ps r = btPkOff ps' r := fun r hr => by
            dsimp [btPkOff]; rw [hps1, List.take_append_of_le_length (by simp; omega),
              List.take_take, min_eq_left (by omega)]
          have hget_last : ps[k' - 1]'(by omega) = (aP, bP + 1) := by
            have hlt0 : (ps'.take (k' - 1)).length = k' - 1 := by
              rw [List.length_take]; exact min_eq_left (Nat.sub_le k' 1)
            simp only [hps1]; rw [List.getElem_append_right (by rw [hlt0])]; simp [hlt0]
          have hget_lo : ∀ r (hr : r < k' - 1), ps[r]'(by omega) = ps'[r]'(by omega) := fun r hr =>
            by simp only [hps1]; rw [List.getElem_append_left (by simp; omega)]
               exact List.getElem_take
          rw [hfr (k - 1) (by omega), hfr (btPeaks s'.2).length (by omega)]
          have hk'e : (btPeaks s'.2).length = k' := rfl
          simp only [hk'e, ↓reduceIte, Nat.succ_ne_zero]
          have hpre_len : btPkOff ps' (k' - 1) + aP ≤ n - 1 - kt := by
            have hst : btPkOff ps' (k' - 1 + 1) = btPkOff ps' (k' - 1) + aP + bP :=
              (hpblk' (k' - 1) hk'm1).1
            rw [Nat.sub_add_cancel hkp'0, hptot', hln'] at hst; omega
          have hdr_last : btDarts T s'.1 s'.2 (btPkOff ps' (k' - 1) + aP) =
              ds (btPkOff ps (k' - 1) + aP) := by rw [hoff' _ le_rfl]; exact hds'_lo _ hpre_len
          simp only [show k - 2 - 0 = k' - 1 by omega, show k' - 1 - 0 = k' - 1 by omega,
            hget_last, show (btPeaks s'.2)[k' - 1]'(by omega) = (aP, bP) from rfl,
            show btPkOff (btPeaks s'.2) (k' - 1) = btPkOff ps' (k' - 1) from rfl, hdr_last,
            show ∀ v, v - (bP + 1) = v - 1 - bP by intro; omega]
          congr 1; refine hfl_eq (show k - 1 - 1 = (btPeaks s'.2).length - 1 by
            rw [hk'e]; omega) _ _ fun i hi => ?_
          have hr_lt : k' - 2 - i < k' - 1 := by omega
          have hdr_lo : btDarts T s'.1 s'.2
              (btPkOff ps' (k' - 2 - i) + (ps'[k' - 2 - i]'(by omega)).1) =
              ds (btPkOff ps (k' - 2 - i) + (ps[k' - 2 - i]'(by omega)).1) := by
            rw [hget_lo _ hr_lt, hoff' _ (by omega)]; refine hds'_lo _ ?_
            have hst : btPkOff ps' (k' - 2 - i + 1) =
              btPkOff ps' (k' - 2 - i) + (ps'[k' - 2 - i]'(by omega)).1 +
                (ps'[k' - 2 - i]'(by omega)).2 := (hpblk' (k' - 2 - i) (by omega)).1
            have hmn : btPkOff ps' (k' - 2 - i + 1) ≤ btPkOff ps' (k' - 1) :=
              hpk_mono ps' (k' - 2 - i + 1) (k' - 1) (by omega)
            omega
          have he1 : k - 1 - 1 - (i + 1) = k' - 2 - i := by omega
          have he2 : k' - 1 - (i + 1) = k' - 2 - i := by omega
          have he3 : k - 2 - (i + 1) = k' - 2 - i := by omega
          simp only [he2, he3]
          have hof0 : btPkOff ps (k' - 2 - i) = btPkOff ps' (k' - 2 - i) :=
            hoff' (k' - 2 - i) (by omega)
          have hpk_eq : btPkOff (btPeaks s'.2) (k' - 2 - i) = btPkOff ps' (k' - 2 - i) := rfl
          simp only [show (btPeaks s'.2)[k' - 2 - i]'(by omega) =
              ps'[k' - 2 - i]'(by omega) from rfl,
            hget_lo _ hr_lt, hof0, hpk_eq, hdr_lo]
  intro i ⟨lv, hlv⟩; induction lv with
  | zero =>
    rcases hw_m0 i ⟨0, hlv⟩ rfl with ⟨hm0, _⟩
    have hh_pos : 0 < T.mult * T.numEdges := hh
    rcases hw_top i ⟨h - 1, Nat.sub_lt hh_pos Nat.one_pos⟩
      (Nat.sub_add_cancel hh_pos) with ⟨_, htp⟩
    change btOmega T (btW T i ⟨0, hlv⟩) =
      btW T ⟨(i.1 + 0) % e, Nat.mod_lt _ he⟩ ⟨h - 1, Nat.sub_lt hh_pos Nat.one_pos⟩
    have hi : (⟨(i.1 + 0) % e, Nat.mod_lt _ he⟩ : Fin e) = i :=
      Fin.ext (by dsimp only; rw [add_zero, Nat.mod_eq_of_lt i.2])
    rw [hm0, hi, htp]
    set d := btD0s T i; set v₀ := T.valency d.fst
    have hv₀ : 1 ≤ v₀ := (hval.2.1 d.fst).2.2
    dsimp only [btOmega, btMouth]
    apply Prod.ext
    · rw [List.length_replicate, hd_rep]; change btPrev T ((btPrev T)^[v₀ - 1] d) = d
      rw [← Function.iterate_succ_apply' (btPrev T), Nat.succ_eq_add_one,
        show v₀ - 1 + 1 = T.valency d.fst by omega]
      exact hprev_per d
    · set s0 : List Bool := List.replicate (T.valency d.fst - 1) false
      have hpr : btPeaks s0 = [(0, T.valency d.fst - 1)] := hpk_rep_f (T.valency d.fst - 1)
      have hln1 : (btPeaks s0).length = 1 := by rw [hpr]; rfl
      rw [hfr _ (by rw [hln1]; exact Nat.one_pos)]
      have htl0 : ∀ {M : ℕ} (fn : Fin M → List Bool), M = 0 →
          (List.finRange M).flatMap fn = [] := by rintro _ _ rfl; rfl
      rw [htl0 _ (show (btPeaks s0).length - 1 = 0 by rw [hln1]), List.append_nil]
      dsimp only
      have hr0 : (btPeaks s0).length - 1 - 0 = 0 := by rw [hln1]
      have hab : (btPeaks s0)[(btPeaks s0).length - 1 - 0]'(by rw [hln1]; omega) =
          (0, T.valency d.fst - 1) := by simp_rw [hr0, hpr]; rfl
      have hoff0 : btPkOff (btPeaks s0) ((btPeaks s0).length - 1 - 0) = 0 := by rw [hr0]; rfl
      have hds0 : btDarts T d s0 0 = d := by simp only [btDarts]
      rw [if_pos rfl, if_pos hr0, hab, hoff0, add_zero, hds0]
      change List.replicate (T.valency d.fst - 1 - (T.valency d.fst - 1)) false ++
        List.replicate (T.valency d.snd - 1 - 0) true = _
      rw [tsub_self, tsub_zero, List.replicate_zero, List.nil_append]
  | succ lv ih =>
    have h2 := hom_step (btW T i ⟨lv, by omega⟩) (btW T i ⟨lv + 1, hlv⟩)
      (hw_val i ⟨lv, by omega⟩) (hw_ru i ⟨lv, by omega⟩ hlv)
    rw [ih (by omega), hw_ld _ _ (by dsimp; omega)] at h2
    refine (Option.some.inj h2.symm).trans ?_
    exact congrArg₂ (btW T) (Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc]))
      (Fin.ext (by dsimp; omega))

end Mathoverflow345357
