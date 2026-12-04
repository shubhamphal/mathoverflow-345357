module

public import Mathoverflow345357.MeshTubeEngine

/-!
# Connected self-injective cyclic Nakayama algebras and truncated polynomials

Supporting module for `Mathoverflow345357` (MathOverflow 345357, asked by Mare on
November 6, 2019). Establishes the representation theory and split stable-tube structure
of connected self-injective cyclic Nakayama algebras `CyclicNakayamaAlgebra K e L` and
truncated polynomial algebras `K[X]/(X^n)` over an arbitrary field `K` (Section 6).
-/

@[expose] public section

namespace Mathoverflow345357

universe u

/-! ## Section 6. Connected self-injective cyclic Nakayama algebras and `K[X]/(X^n)` -/

/-- Explicit uniserial left module `K^d` (`1 ≤ d ≤ L`) over `CyclicNakayamaAlgebra K e L` with
socle at vertex `i` (basis `t : Fin d` at `(i + t) % e`, arrow `α_j` shifting `t + 1 ↦ t`). -/
def nakShift {e : ℕ} (he : 0 < e) (i : Fin e) (t : ℕ) : Fin e :=
  ⟨(i.1 + t) % e, Nat.mod_lt _ he⟩

private noncomputable def nakActHom (K : Type u) [Field K] {e L : ℕ} (he : 0 < e)
    (d : ℕ) (hdL : d ≤ L) (i : Fin e) :
    CyclicNakayamaAlgebra K e L →ₐ[K] Module.End K (Fin d → K) := by
  let gen : Fin e ⊕ Fin e → Module.End K (Fin d → K)
    | Sum.inl j =>
        { toFun := fun f t => if nakShift he i t.1 = j then f t else 0
          map_add' := fun f g => by ext t; dsimp; split_ifs <;> simp
          map_smul' := fun c f => by ext t; dsimp; split_ifs <;> simp }
    | Sum.inr j =>
        { toFun := fun f t =>
            if h : nakShift he i t.1 = j ∧ t.1 + 1 < d then f ⟨t.1 + 1, h.2⟩ else 0
          map_add' := fun f g => by ext t; dsimp; split_ifs <;> simp
          map_smul' := fun c f => by ext t; dsimp; split_ifs <;> simp }
  let φ : FreeAlgebra K (Fin e ⊕ Fin e) →ₐ[K] Module.End K (Fin d → K) :=
    FreeAlgebra.lift K gen
  have hpath : ∀ (k : ℕ) (j : Fin e) (f : Fin d → K) (t : Fin d),
      φ (cyclicNakayamaPath K e k j) f t =
        if h : nakShift he i t.1 = j ∧ t.1 + k < d then f ⟨t.1 + k, h.2⟩ else 0 := by
    intro k; induction k with
    | zero =>
      intro j f t; simp [cyclicNakayamaPath, φ, gen, t.2]
    | succ k ih =>
      intro j f t
      simp only [cyclicNakayamaPath, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, φ,
        gen, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hj : nakShift he i t.1 = j
      · by_cases ht1 : t.1 + 1 < d
        · rw [dif_pos ⟨hj, ht1⟩, ih]
          have hnxt : nakShift he i (t.1 + 1) = ⟨(j.1 + 1) % e, Nat.mod_lt _ he⟩ := by
            apply Fin.ext; dsimp [nakShift]
            have hji : (i.1 + t.1) % e = j.1 := congrArg Fin.val hj
            rw [← add_assoc, ← Nat.mod_add_mod, hji]
          by_cases htk : t.1 + (k + 1) < d
          · rw [dif_pos ⟨hnxt, by dsimp; omega⟩, dif_pos ⟨hj, htk⟩]; congr 1; apply Fin.ext;
            dsimp; omega
          · rw [dif_neg (fun h => htk (by have := h.2; dsimp at this; omega)), dif_neg (fun h =>
            htk h.2)]
        · rw [dif_neg (fun h => ht1 h.2), dif_neg (fun h => ht1 (by omega))]
      · rw [dif_neg (fun h => hj h.1), dif_neg (fun h => hj h.1)]
  refine RingQuot.liftAlgHom K ⟨φ, ?_⟩
  intro x y hrel; apply LinearMap.ext; intro f; apply funext; intro t
  induction hrel with
  | idem j =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply]
    simp only [gen, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
  | orth j₁ j₂ hne =>
    simp only [φ, map_mul, map_zero, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
      LinearMap.zero_apply, Pi.zero_apply]
    simp only [gen, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · rfl
    · rfl
  | sum_one =>
    simp [φ, map_sum, LinearMap.sum_apply, Finset.sum_apply, gen]
  | arrow_src j =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply]
    simp only [gen, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1 h2 h2
    · rfl
    · rfl
    · exact absurd h2.1 h1
    · rfl
  | arrow_tgt j _ =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply]
    simp only [gen, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1 h2
    · rfl
    · exfalso; apply h2; apply Fin.ext; dsimp [nakShift]
      have hjv : (i.1 + t.1) % e = j.1 := congrArg Fin.val h1.1
      rw [← add_assoc, ← Nat.mod_add_mod, hjv]
    · rfl
  | nilp j =>
    rw [hpath L j f t, map_zero, LinearMap.zero_apply, Pi.zero_apply,
      dif_neg (fun h => by have := h.2; omega)]

/-- Wrapper type for the uniserial `CyclicNakayamaAlgebra K e L`-module of length `d` and socle `i`,
carrying its canonical left module and `K`-scalar tower structures via local defs. -/
private abbrev NakMod (K : Type u) (d : ℕ) : Type u := Fin d → K

private noncomputable abbrev nakModInst {K : Type u} [Field K] {e L : ℕ} (he : 0 < e)
    (d : ℕ) (hdL : d ≤ L) (i : Fin e) :
    let _ : AddCommGroup (NakMod K d) := Pi.addCommGroup
    Module (CyclicNakayamaAlgebra K e L) (NakMod K d) :=
  Module.compHom (Fin d → K) (nakActHom K he d hdL i).toRingHom

private lemma nakModTower {K : Type u} [Field K] {e L : ℕ} (he : 0 < e)
    (d : ℕ) (hdL : d ≤ L) (i : Fin e) :
    let _ : AddCommGroup (NakMod K d) := Pi.addCommGroup
    let _ : Module K (NakMod K d) := Pi.module _ _ _
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d) := nakModInst he d hdL i
    IsScalarTower K (CyclicNakayamaAlgebra K e L) (NakMod K d) := by
  let _ : AddCommGroup (NakMod K d) := Pi.addCommGroup
  let _ : Module K (NakMod K d) := Pi.module _ _ _
  let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d) := nakModInst he d hdL i
  refine IsScalarTower.of_algebraMap_smul fun c f => ?_
  change (nakActHom K he d hdL i) (algebraMap K _ c) f = c • f
  rw [AlgHom.commutes]; rfl

/-- Canonical generators `e_j, α_j, path k j` inside `CyclicNakayamaAlgebra K e L`. -/
noncomputable def nakIdem (K : Type u) [Field K] (e L : ℕ) (j : Fin e) :
    CyclicNakayamaAlgebra K e L :=
  RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inl j))

/-- Canonical arrow generator `alpha_j` in `CyclicNakayamaAlgebra K e L`. -/
noncomputable def nakArr (K : Type u) [Field K] (e L : ℕ) (j : Fin e) :
    CyclicNakayamaAlgebra K e L :=
  RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr j))

/-- Length-`k` path element starting at vertex `j` in `CyclicNakayamaAlgebra K e L`. -/
noncomputable def nakPath (K : Type u) [Field K] (e L k : ℕ) (j : Fin e) :
    CyclicNakayamaAlgebra K e L :=
  RingQuot.mkAlgHom K _ (cyclicNakayamaPath K e k j)

lemma nakRel_eq {K : Type u} [Field K] {e L : ℕ} {x y : FreeAlgebra K (Fin e ⊕ Fin e)}
    (h : CyclicNakayamaRel K e L x y) :
    RingQuot.mkAlgHom K (CyclicNakayamaRel K e L) x =
      RingQuot.mkAlgHom K (CyclicNakayamaRel K e L) y :=
  RingQuot.mkAlgHom_rel K h

lemma nakAlgebra_rels (K : Type u) [Field K] {e L : ℕ} (he : 0 < e) :
    (∀ i : Fin e, nakIdem K e L i * nakIdem K e L i = nakIdem K e L i) ∧
    (∀ i j : Fin e, i ≠ j → nakIdem K e L i * nakIdem K e L j = 0) ∧
    (∑ i : Fin e, nakIdem K e L i) = 1 ∧
    (∀ i : Fin e, nakIdem K e L i * nakArr K e L i = nakArr K e L i) ∧
    (∀ i : Fin e, nakArr K e L i * nakIdem K e L (nakShift he i 1) = nakArr K e L i) ∧
    (∀ i : Fin e, nakPath K e L L i = 0) ∧
    (∀ i : Fin e, nakPath K e L 0 i = nakIdem K e L i) ∧
    (∀ k (i : Fin e), nakPath K e L (k + 1) i =
      nakArr K e L i * nakPath K e L k (nakShift he i 1)) :=
  ⟨fun i => (map_mul (RingQuot.mkAlgHom K _) _ _).symm.trans
      (nakRel_eq (CyclicNakayamaRel.idem i)),
   fun i j h => (map_mul (RingQuot.mkAlgHom K _) _ _).symm.trans
      ((nakRel_eq (CyclicNakayamaRel.orth i j h)).trans (map_zero _)),
   (map_sum (RingQuot.mkAlgHom K _) _ _).symm.trans
      ((nakRel_eq CyclicNakayamaRel.sum_one).trans (map_one _)),
   fun i => (map_mul (RingQuot.mkAlgHom K _) _ _).symm.trans
      (nakRel_eq (CyclicNakayamaRel.arrow_src i)),
   fun i => (map_mul (RingQuot.mkAlgHom K _) _ _).symm.trans
      (nakRel_eq (CyclicNakayamaRel.arrow_tgt i he)),
   fun i => (nakRel_eq (CyclicNakayamaRel.nilp i)).trans (map_zero _),
   fun _ => rfl,
   fun _ _ => map_mul (RingQuot.mkAlgHom K _) _ _⟩

lemma nakPath_mul {K : Type u} [Field K] {e L : ℕ} (he : 0 < e) :
    ∀ (k₁ k₂ : ℕ) (i j : Fin e),
      nakPath K e L k₁ i * nakPath K e L k₂ j =
        if j = nakShift he i k₁ then nakPath K e L (k₁ + k₂) i else 0 := by
  rcases nakAlgebra_rels K he with ⟨hid, hor, _, _, hat, _, hp0, hps⟩
  have hsrc : ∀ k (j : Fin e), nakIdem K e L j * nakPath K e L k j = nakPath K e L k j := by
    intro k j; cases k with
    | zero => exact hid j
    | succ k =>
      rw [hps, ← mul_assoc, (nakAlgebra_rels K he).2.2.2.1 j]
  have hsrc0 : ∀ k (i j : Fin e), i ≠ j → nakIdem K e L i * nakPath K e L k j = 0 := by
    intro k i j hne; rw [← hsrc k j, ← mul_assoc, hor i j hne, zero_mul]
  intro k₁; induction k₁ with
  | zero =>
    intro k₂ i j
    have hsi : nakShift he i 0 = i := Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2])
    rw [hp0, hsi, zero_add]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, hsrc]
    · rw [if_neg h, hsrc0 k₂ i j (Ne.symm h)]
  | succ k₁ ih =>
    intro k₂ i j
    have hsh : nakShift he (nakShift he i 1) k₁ = nakShift he i (k₁ + 1) :=
      Fin.ext (by simp [nakShift, Nat.mod_add_mod, add_assoc, add_comm 1 k₁])
    rw [hps, mul_assoc, ih k₂ (nakShift he i 1) j, hsh]
    split_ifs with h
    · rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, ← hps]
    · rw [mul_zero]

/-- Explicit `K`-basis `{nakPath K e L k i | i : Fin e, k : Fin L}` of `CyclicNakayamaAlgebra K e L`
(`e ≥ 1, L ≥ 1`), giving `finrank K = e * L` and `P_i ≃ₗ[A] A e_{i + L - 1}`. -/
lemma nakAlgebra_span_and_indep (K : Type u) [Field K] {e L : ℕ} (he : 0 < e)
    (hL : 0 < L) :
    (∀ a : CyclicNakayamaAlgebra K e L, ∃ c : Fin e → Fin L → K,
      a = ∑ i : Fin e, ∑ k : Fin L, c i k • nakPath K e L k.1 i) ∧
    (∀ c : Fin e → Fin L → K,
      (∑ i : Fin e, ∑ k : Fin L, c i k • nakPath K e L k.1 i) = 0 → c = 0) := by
  rcases nakAlgebra_rels K he with ⟨_, _, hsum, _, _, hnil, hp0, hps⟩
  let S : Subalgebra K (CyclicNakayamaAlgebra K e L) :=
    { carrier := {a | ∃ c : Fin e → Fin L → K,
        a = ∑ i : Fin e, ∑ k : Fin L, c i k • nakPath K e L k.1 i}
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        have hpath_le : ∀ m (i : Fin e), m ≥ L → nakPath K e L m i = 0 := by
          intro m i hm
          have aux : ∀ d (j : Fin e), nakPath K e L (d + L) j = 0 := by
            intro d; induction d with
            | zero => intro j; simpa using hnil j
            | succ d ih => intro j; rw [Nat.succ_add, hps, ih, mul_zero]
          simpa [show m - L + L = m by omega] using aux (m - L) i
        have hpair : ∀ (i₁ i₂ : Fin e) (k₁ k₂ : Fin L),
            ∃ c : Fin e → Fin L → K, nakPath K e L k₁.1 i₁ * nakPath K e L k₂.1 i₂ =
              ∑ i, ∑ k, c i k • nakPath K e L k.1 i := fun i₁ i₂ k₁ k₂ => by
          rw [nakPath_mul he]
          by_cases hj : i₂ = nakShift he i₁ k₁.1
          · rw [if_pos hj]
            by_cases hlt : k₁.1 + k₂.1 < L
            · refine ⟨fun i k => if i = i₁ ∧ k = ⟨k₁.1 + k₂.1, hlt⟩ then 1 else 0, ?_⟩
              simp [ite_and]
            · refine ⟨0, by rw [hpath_le _ _ (by omega)]; simp⟩
          · exact ⟨0, by simp [hj]⟩
        have hcl_add : ∀ x y, (∃ c : Fin e → Fin L → K, x = ∑ i, ∑ k, c i k • nakPath K e L k.1 i) →
            (∃ c : Fin e → Fin L → K, y = ∑ i, ∑ k, c i k • nakPath K e L k.1 i) →
            ∃ c : Fin e → Fin L → K, x + y = ∑ i, ∑ k, c i k • nakPath K e L k.1 i := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨fun i k => a i k + b i k, by simp [add_smul, Finset.sum_add_distrib]⟩
        have hcl_smul : ∀ (r : K) x,
            (∃ c : Fin e → Fin L → K, x = ∑ i, ∑ k, c i k • nakPath K e L k.1 i) →
            ∃ c : Fin e → Fin L → K, r • x = ∑ i, ∑ k, c i k • nakPath K e L k.1 i := by
          rintro r _ ⟨a, rfl⟩
          exact ⟨fun i k => r * a i k, by simp [Finset.smul_sum, mul_smul]⟩
        have hcl_sum : ∀ {α : Type} (s : Finset α) (fn : α → CyclicNakayamaAlgebra K e L),
            (∀ z ∈ s, ∃ c : Fin e → Fin L → K, fn z = ∑ i, ∑ k, c i k • nakPath K e L k.1 i) →
            ∃ c : Fin e → Fin L → K, (∑ z ∈ s, fn z) = ∑ i, ∑ k, c i k • nakPath K e L k.1 i := by
          classical
          intro α s fn; refine Finset.induction_on s (fun _ => ⟨0, by simp⟩) fun z s hz ih hs => ?_
          rw [Finset.sum_insert hz]
          exact hcl_add _ _ (hs z (Finset.mem_insert_self z s))
            (ih fun w hw => hs w (Finset.mem_insert_of_mem hw))
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
        refine hcl_sum (α := Fin e) Finset.univ _ fun i₁ _ =>
          hcl_sum (α := Fin L) Finset.univ _ fun k₁ _ =>
          hcl_sum (α := Fin e) Finset.univ _ fun i₂ _ =>
          hcl_sum (α := Fin L) Finset.univ _ fun k₂ _ =>
            hcl_smul (c₂ i₂ k₂) _ (hcl_smul (c₁ i₁ k₁) _ (hpair i₁ i₂ k₁ k₂))
      one_mem' := ⟨fun _ k => if k = ⟨0, hL⟩ then 1 else 0, by simp [hp0, hsum]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨fun i k => a i k + b i k, by simp [add_smul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun r =>
        ⟨fun _ k => if k = ⟨0, hL⟩ then r else 0, by
          simp [hp0, ← Finset.smul_sum, hsum, Algebra.algebraMap_eq_smul_one]⟩ }
  have hgen : ∀ g : Fin e ⊕ Fin e,
      RingQuot.mkAlgHom K (CyclicNakayamaRel K e L) (FreeAlgebra.ι K g) ∈ S := by
    rintro (j | j)
    · refine ⟨fun i k => if i = j ∧ k = ⟨0, hL⟩ then 1 else 0, ?_⟩
      simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_product', Finset.univ_product_univ]
      rw [Finset.sum_eq_single (j, ⟨0, hL⟩)
        (fun ⟨_, _⟩ _ h => if_neg (by simpa [Prod.ext_iff] using h))
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]; rfl
    · by_cases hL1 : 1 < L
      · refine ⟨fun i k => if i = j ∧ k = ⟨1, hL1⟩ then 1 else 0, ?_⟩
        simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_product', Finset.univ_product_univ]
        rw [Finset.sum_eq_single (j, ⟨1, hL1⟩) (fun ⟨_, _⟩ _ h =>
          if_neg (by simpa [Prod.ext_iff] using h))
          (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]
        dsimp only; rw [hps 0 j, hp0]; exact ((nakAlgebra_rels K he).2.2.2.2.1 j).symm
      · have hL_eq : L = 1 := by omega
        refine ⟨0, ?_⟩; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
        have hn := hnil j; subst hL_eq
        rw [hps 0 j, hp0, (nakAlgebra_rels K he).2.2.2.2.1 j] at hn; exact hn
  refine ⟨fun a => ?_, fun c hc => ?_⟩
  · rcases RingQuot.mkAlgHom_surjective K (CyclicNakayamaRel K e L) a with ⟨x, rfl⟩
    refine FreeAlgebra.induction K (Fin e ⊕ Fin e)
      (fun r => by rw [AlgHom.commutes]; exact S.algebraMap_mem r)
      (fun g => hgen g) (fun _ _ hx hy => by rw [map_mul]; exact S.mul_mem hx hy)
      (fun _ _ hx hy => by rw [map_add]; exact S.add_mem hx hy) x
  · -- Evaluate on `NakMod K L` at socle `i₀` and basis vector `Pi.single (Fin.last (L - 1)) 1`.
    funext i₀ k₀
    -- Choose `i₁` so that `nakShift he i₁ (L - 1 - k₀.1) = i₀`, evaluate at `t = L - 1 - k₀.1`:
    let t₀ : Fin L := ⟨L - 1 - k₀.1, by omega⟩
    let i₁ : Fin e := ⟨(i₀.1 + e - t₀.1 % e) % e, Nat.mod_lt _ he⟩
    have hsh1 : nakShift he i₁ t₀.1 = i₀ := Fin.ext (by
      dsimp [nakShift, i₁]
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
        show i₀.1 + e - t₀.1 % e + t₀.1 % e = i₀.1 + e by
          have := Nat.mod_lt t₀.1 he; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
    let v : Fin L → K := fun s => if s.1 = L - 1 then 1 else 0
    have hact : ∀ (i : Fin e) (k : Fin L),
        nakActHom K he L le_rfl i₁ (nakPath K e L k.1 i) v t₀ =
          if i = i₀ ∧ k = k₀ then 1 else 0 := fun i k => by
      have hp : ∀ (m : ℕ) (j : Fin e) (t : Fin L),
          nakActHom K he L le_rfl i₁ (nakPath K e L m j) v t =
            if h : nakShift he i₁ t.1 = j ∧ t.1 + m < L then v ⟨t.1 + m, h.2⟩ else 0 := by
        intro m; induction m with
        | zero => intro j t; simp [nakPath, cyclicNakayamaPath, nakActHom,
          RingQuot.liftAlgHom_mkAlgHom_apply, t.2]
        | succ m ih =>
          intro j t; rw [hps, map_mul, Module.End.mul_apply]
          have ha : ∀ w : Fin L → K,
              nakActHom K he L le_rfl i₁ (nakArr K e L j) w t =
                if h : nakShift he i₁ t.1 = j ∧ t.1 + 1 < L then w ⟨t.1 + 1, h.2⟩ else 0 :=
            fun _ => by simp [nakActHom, nakArr]
          rw [ha]
          by_cases h1 : nakShift he i₁ t.1 = j ∧ t.1 + 1 < L
          · rw [dif_pos h1, ih]
            have hnxt : nakShift he i₁ (t.1 + 1) = nakShift he j 1 := Fin.ext (by
              have hjv : (i₁.1 + t.1) % e = j.1 := congrArg Fin.val h1.1
              dsimp [nakShift]; rw [← add_assoc, ← Nat.mod_add_mod, hjv])
            by_cases hm : t.1 + (m + 1) < L
            · rw [dif_pos ⟨hnxt, by dsimp; omega⟩, dif_pos ⟨h1.1, hm⟩]
              exact congrArg v (Fin.ext (by dsimp; omega))
            · rw [dif_neg (fun h => hm (by dsimp at h; omega)), dif_neg (fun h => hm h.2)]
          · rw [dif_neg h1, dif_neg (fun h => h1 ⟨h.1, by omega⟩)]
      rw [hp k.1 i t₀, hsh1]
      by_cases hi : i₀ = i
      · subst hi
        by_cases hk : t₀.1 + k.1 < L
        · rw [dif_pos ⟨rfl, hk⟩]; dsimp [v, t₀]
          by_cases hkk : k = k₀
          · subst hkk; simp [show L - 1 - k.1 + k.1 = L - 1 by have := k.2; omega]
          · have hne := Fin.val_ne_of_ne hkk
            simp [hkk, show L - 1 - k₀.1 + k.1 ≠ L - 1 by have := k₀.2; omega]
        · have hne : k ≠ k₀ := fun h => hk (by subst h; dsimp [t₀]; have := k.2; omega)
          simp [hk, hne]
      · simp [hi, Ne.symm hi]
    have h0 := congrFun (LinearMap.congr_fun
      (congrArg (nakActHom K he L le_rfl i₁) hc) v) t₀
    simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      hact, mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_eq_single i₀
      (fun i _ h => Finset.sum_eq_zero fun _ _ => if_neg fun u => h u.1)
      (by simp), Finset.sum_eq_single k₀ (fun k _ h => if_neg fun u => h u.2) (by simp),
      if_pos ⟨rfl, rfl⟩] at h0
    exact h0

/-- For `n ≥ 1`, `CyclicNakayamaAlgebra K 1 n ≃ₐ[K] (Polynomial K ⧸ Ideal.span {X ^ n})`. -/
noncomputable def cyclicNakayamaOneEquivTruncPoly (K : Type u) [Field K] {n : ℕ}
    (_hn : 0 < n) :
    CyclicNakayamaAlgebra K 1 n ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) := by
  let Q := Polynomial K ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))
  let mkQ : Polynomial K →ₐ[K] Q := Ideal.Quotient.mkₐ K _
  let xQ : Q := mkQ Polynomial.X
  have hxQ_pow : xQ ^ n = 0 := by
    change mkQ (Polynomial.X ^ n) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let toQ : CyclicNakayamaAlgebra K 1 n →ₐ[K] Q := by
    let φ : FreeAlgebra K (Fin 1 ⊕ Fin 1) →ₐ[K] Q :=
      FreeAlgebra.lift K fun g => match g with | Sum.inl _ => 1 | Sum.inr _ => xQ
    have hpath : ∀ k (i : Fin 1), φ (cyclicNakayamaPath K 1 k i) = xQ ^ k := by
      intro k; induction k with
      | zero => intro _; simp [cyclicNakayamaPath, φ]
      | succ k ih => intro _; simp [cyclicNakayamaPath, φ, ih, pow_succ']
    refine RingQuot.liftAlgHom K ⟨φ, ?_⟩
    intro a b hr; induction hr with
    | idem _ => simp [φ]
    | orth i j h => exact absurd (Subsingleton.elim i j) h
    | sum_one => simp [φ]
    | arrow_src _ => simp [φ]
    | arrow_tgt _ _ => simp [φ]
    | nilp i => rw [hpath n i, hxQ_pow, map_zero]
  let fromP : Polynomial K →ₐ[K] CyclicNakayamaAlgebra K 1 n :=
    Polynomial.aeval (nakArr K 1 n 0)
  have harr_pow : ∀ k, nakArr K 1 n 0 ^ k = nakPath K 1 n k 0 := by
    rcases nakAlgebra_rels K Nat.one_pos with ⟨_, _, hsum, _, hat, _, hp0, hps⟩
    have he0 : nakIdem K 1 n 0 = 1 := by simpa using hsum
    intro k; induction k with
    | zero => rw [pow_zero, hp0, he0]
    | succ k ih => rw [pow_succ', ih, hps]; rfl
  have hker : Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K)) ≤
      RingHom.ker fromP.toRingHom := by
    rw [Ideal.span_le]; rintro _ rfl
    change fromP (Polynomial.X ^ n) = 0
    simp only [fromP, map_pow, Polynomial.aeval_X, harr_pow n]
    exact (nakAlgebra_rels K Nat.one_pos).2.2.2.2.2.1 0
  let fromQ : Q →ₐ[K] CyclicNakayamaAlgebra K 1 n := Ideal.Quotient.liftₐ _ fromP hker
  have hgf : fromQ.comp toQ = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext'; ext g
    rcases g with i | i <;> rw [Subsingleton.elim i 0]
    · change fromQ (toQ (nakIdem K 1 n 0)) = nakIdem K 1 n 0
      have ht : toQ (nakIdem K 1 n 0) = 1 := by simp [toQ, nakIdem]
      rw [ht, map_one]
      have hs1 := (nakAlgebra_rels K (L := n) Nat.one_pos).2.2.1
      rw [Fin.sum_univ_one] at hs1; exact hs1.symm
    · change fromQ (toQ (nakArr K 1 n 0)) = nakArr K 1 n 0
      have ht : toQ (nakArr K 1 n 0) = xQ := by simp [toQ, nakArr]
      rw [ht]; change fromP Polynomial.X = _; simp [fromP]
  have hfg : toQ.comp fromQ = AlgHom.id K Q := by
    apply AlgHom.ext; intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
    have : (toQ.comp fromQ).comp (Ideal.Quotient.mkₐ K _) = Ideal.Quotient.mkₐ K _ :=
      Polynomial.algHom_ext (by
        change toQ (fromP Polynomial.X) = xQ; simp [fromP, toQ, nakArr])
    exact AlgHom.congr_fun this p
  exact AlgEquiv.ofAlgHom toQ fromQ hfg hgf

/-- Transport of `IsGreatAlgebra` and `IsUnimodularGreatAlgebra` along a `K`-algebra equivalence. -/
private lemma projQuotHom_finrank_eq {K E₁ E₂ : Type u} [Field K] [Ring E₁] [Algebra K E₁]
    [Ring E₂] [Algebra K E₂] (ρ : E₁ ≃ₐ[K] E₂) (e₁ : E₁) (e₂ : E₂)
    (eqI : leftProjIdeal E₁ e₁ ≃ₗ[K] leftProjIdeal E₂ e₂)
    (heqI_sm : ∀ (a : E₁) (x : leftProjIdeal E₁ e₁), eqI (a • x) = ρ a • eqI x)
    (M₁ : Submodule E₁ (leftProjIdeal E₁ e₁)) (M₂ : Submodule E₂ (leftProjIdeal E₂ e₂))
    (hM : ∀ y : leftProjIdeal E₂ e₂, y ∈ M₂ ↔ eqI.symm y ∈ M₁) :
    Module.finrank K (leftProjIdeal E₁ e₁ →ₗ[E₁] (leftProjIdeal E₁ e₁ ⧸ M₁)) =
      Module.finrank K (leftProjIdeal E₂ e₂ →ₗ[E₂] (leftProjIdeal E₂ e₂ ⧸ M₂)) := by
  have heqI_sym : ∀ (b : E₂) (y : leftProjIdeal E₂ e₂), eqI.symm (b • y) = ρ.symm b • eqI.symm y :=
    fun b y => eqI.injective (by
      rw [eqI.apply_symm_apply, heqI_sm, ρ.apply_symm_apply, eqI.apply_symm_apply])
  have hM1 : ∀ x : leftProjIdeal E₁ e₁, x ∈ M₁ ↔ eqI x ∈ M₂ := fun x => by
    rw [hM, eqI.symm_apply_apply]
  let qF : (leftProjIdeal E₁ e₁ ⧸ M₁) →ₗ[K] (leftProjIdeal E₂ e₂ ⧸ M₂) :=
    Submodule.liftQ (M₁.restrictScalars K) ((M₂.restrictScalars K).mkQ.comp eqI.toLinearMap)
      fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr ((hM1 x).mp hx)
  let qB : (leftProjIdeal E₂ e₂ ⧸ M₂) →ₗ[K] (leftProjIdeal E₁ e₁ ⧸ M₁) :=
    Submodule.liftQ (M₂.restrictScalars K) ((M₁.restrictScalars K).mkQ.comp eqI.symm.toLinearMap)
      fun y hy => (Submodule.Quotient.mk_eq_zero _).mpr ((hM y).mp hy)
  have hqFB : ∀ z, qB (qF z) = z := fun z =>
    Submodule.Quotient.induction_on M₁ z fun x =>
      congrArg Submodule.Quotient.mk (eqI.symm_apply_apply x)
  have hqBF : ∀ z, qF (qB z) = z := fun z =>
    Submodule.Quotient.induction_on M₂ z fun y =>
      congrArg Submodule.Quotient.mk (eqI.apply_symm_apply y)
  have hqF_sm : ∀ (b : E₂) z, qF (ρ.symm b • z) = b • qF z := fun b z =>
    Submodule.Quotient.induction_on M₁ z fun x =>
      congrArg Submodule.Quotient.mk
        ((heqI_sm (ρ.symm b) x).trans (congrArg (· • eqI x) (ρ.apply_symm_apply b)))
  have hqB_sm : ∀ (a : E₁) z, qB (ρ a • z) = a • qB z := fun a z =>
    Submodule.Quotient.induction_on M₂ z fun y =>
      congrArg Submodule.Quotient.mk
        ((heqI_sym (ρ a) y).trans (congrArg (· • eqI.symm y) (ρ.symm_apply_apply a)))
  exact LinearEquiv.finrank_eq (R := K)
    { toFun := fun f =>
        { toFun := fun y => qF (f (eqI.symm y))
          map_add' := fun a b => by rw [map_add, map_add, map_add]
          map_smul' := fun b y => by
            change qF (f (eqI.symm (b • y))) = b • qF (f (eqI.symm y))
            rw [heqI_sym, f.map_smul, hqF_sm] }
      invFun := fun g =>
        { toFun := fun x => qB (g (eqI x))
          map_add' := fun a b => by rw [map_add, map_add, map_add]
          map_smul' := fun a x => by
            change qB (g (eqI (a • x))) = a • qB (g (eqI x))
            rw [heqI_sm, g.map_smul, hqB_sm] }
      left_inv := fun f => LinearMap.ext fun x =>
        (congrArg (fun u => qB (qF (f u))) (eqI.symm_apply_apply x)).trans (hqFB (f x))
      right_inv := fun g => LinearMap.ext fun y =>
        (congrArg (fun u => qF (qB (g u))) (eqI.apply_symm_apply y)).trans (hqBF (g y))
      map_add' := fun _ _ => LinearMap.ext fun _ => map_add qF _ _
      map_smul' := fun c _ => LinearMap.ext fun _ => map_smul qF c _ }

lemma isGreatAlgebra_of_algEquiv {K A B : Type u} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (φ : A ≃ₐ[K] B) :
    (IsGreatAlgebra K A ↔ IsGreatAlgebra K B) ∧
    (IsUnimodularGreatAlgebra K A ↔ IsUnimodularGreatAlgebra K B) := by
  have imp : ∀ {R S : Type u} [Ring R] [Ring S] [Algebra K R] [Algebra K S] (ψ : R ≃ₐ[K] S),
      (IsGreatAlgebra K S → IsGreatAlgebra K R) ∧
      (IsUnimodularGreatAlgebra K S → IsUnimodularGreatAlgebra K R) := by
    intro R S _ _ _ _ ψ
    have tr : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
        [FiniteDimensional K M],
        ∃ (instS : Module S M) (instT : @IsScalarTower K S M _ instS.toSMul _),
          (IsNCR R M ↔ @IsNCR S _ M _ instS) ∧
          (IsPNCR K R M ↔ @IsPNCR K S _ _ _ M _ _ instS instT) ∧
          (IsUnimodularPNCR K R M ↔ @IsUnimodularPNCR K S _ _ _ M _ _ instS instT) := by
      intro M _ _ _ _ _
      let instS : Module S M := Module.compHom M ψ.symm.toRingHom
      let _ : Module S M := instS
      have instT : IsScalarTower K S M := IsScalarTower.of_algebraMap_smul fun c m => by
        change ψ.symm (algebraMap K S c) • m = c • m
        rw [AlgEquiv.commutes, algebraMap_smul]
      let _ : IsScalarTower K S M := instT
      have hf : FaithfulSMul R M ↔ FaithfulSMul S M :=
        ⟨fun h => ⟨fun {s₁ s₂} hs => ψ.symm.injective (h.eq_of_smul_eq_smul hs)⟩,
         fun h => ⟨fun {r₁ r₂} hr => ψ.injective (h.eq_of_smul_eq_smul fun m => by
           change ψ.symm (ψ r₁) • m = ψ.symm (ψ r₂) • m; simpa using hr m)⟩⟩
      let endEq : Module.End R M ≃ₐ[K] Module.End S M :=
        { toFun := fun f =>
            { toFun := f, map_add' := map_add f
              map_smul' := fun s m => f.map_smul (ψ.symm s) m }
          invFun := fun g =>
            { toFun := g, map_add' := map_add g
              map_smul' := fun r m => by
                have h := g.map_smul (ψ r) m
                exact (congrArg g (congrArg (· • m) (ψ.symm_apply_apply r).symm)).trans
                  (h.trans (congrArg (· • g m) (ψ.symm_apply_apply r))) }
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      have hgd : HasFiniteGlobalDim (Module.End R M) ↔ HasFiniteGlobalDim (Module.End S M) := by
        let re := endEq.toRingEquiv
        have pd_tr : ∀ {E₁ E₂ : Type u} [Ring E₁] [Ring E₂] (ρ : E₁ ≃+* E₂) (k : ℕ)
            {X : Type u} [AddCommGroup X] (m₁ : Module E₁ X) (m₂ : Module E₂ X),
            (∀ e (x : X), @SMul.smul E₁ X m₁.toSMul e x = @SMul.smul E₂ X m₂.toSMul (ρ e) x) →
            @HasProjDimLE E₁ _ k X _ m₁ → @HasProjDimLE E₂ _ k X _ m₂ := by
          have proj_tr : ∀ {E₁ E₂ : Type u} [Ring E₁] [Ring E₂] (ρ : E₁ ≃+* E₂)
              {X : Type u} [AddCommGroup X] (m₁ : Module E₁ X) (m₂ : Module E₂ X),
              (∀ e (x : X), @SMul.smul E₁ X m₁.toSMul e x = @SMul.smul E₂ X m₂.toSMul (ρ e) x) →
              @Module.Projective E₁ _ X _ m₁ → @Module.Projective E₂ _ X _ m₂ :=
            fun {E₁ E₂} _ _ ρ {X} _ m₁ m₂ hsm h0 => by
              let _ : Module E₂ X := m₂
              refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf => ?_
              let _ : Module E₁ X := m₁
              let _ : Module E₁ A := Module.compHom A ρ.toRingHom
              let _ : Module E₁ B := Module.compHom B ρ.toRingHom
              let f₁ : A →ₗ[E₁] B :=
                LinearMap.mk ⟨f, map_add f⟩ fun e x => f.map_smul (ρ e) x
              let g₁ : @LinearMap E₁ E₁ _ _ (RingHom.id E₁) X B _ _ m₁
                  (Module.compHom B ρ.toRingHom) :=
                @LinearMap.mk E₁ E₁ _ _ (RingHom.id E₁) X B _ _ m₁
                  (Module.compHom B ρ.toRingHom) ⟨g, map_add g⟩ fun e x =>
                    (congrArg g (hsm e x)).trans (g.map_smul (ρ e) x)
              rcases Module.projective_lifting_property f₁ g₁ hf with ⟨l, hl⟩
              exact ⟨LinearMap.mk ⟨l, map_add l⟩ fun e x => by
                  have heq : @SMul.smul E₁ X m₁.toSMul (ρ.symm e) x =
                      @SMul.smul E₂ X m₂.toSMul e x :=
                    (hsm (ρ.symm e) x).trans (congrArg (fun r => @SMul.smul E₂ X m₂.toSMul r x)
                      (ρ.apply_symm_apply e))
                  exact (congrArg l heq.symm).trans ((l.map_smul (ρ.symm e) x).trans (by
                    change ρ (ρ.symm e) • l x = e • l x; rw [ρ.apply_symm_apply])),
                LinearMap.ext fun x => LinearMap.congr_fun hl x⟩
          intro E₁ E₂ _ _ ρ k; induction k with
          | zero => intro X _ m₁ m₂ hsm h0; exact proj_tr ρ m₁ m₂ hsm h0
          | succ k ih =>
            intro X _ m₁ m₂ hsm ⟨Q, jQ1, jQ2, hQ, p1, hp1, hk1⟩
            let _ : AddCommGroup Q := jQ1; let _ : Module E₁ Q := jQ2
            let jQ2' : Module E₂ Q := Module.compHom Q ρ.symm.toRingHom
            have hsmQ : ∀ e (q : Q), @SMul.smul E₁ Q jQ2.toSMul e q =
                @SMul.smul E₂ Q jQ2'.toSMul (ρ e) q := fun e q => by
              change @SMul.smul E₁ Q jQ2.toSMul e q =
                @SMul.smul E₁ Q jQ2.toSMul (ρ.symm (ρ e)) q
              rw [ρ.symm_apply_apply]
            let p2 : @LinearMap E₂ E₂ _ _ (RingHom.id E₂) Q X
                jQ1.toAddCommMonoid _ jQ2' m₂ :=
              @LinearMap.mk E₂ E₂ _ _ (RingHom.id E₂) Q X
                jQ1.toAddCommMonoid _ jQ2' m₂ ⟨p1, p1.map_add⟩ fun e q =>
                  (p1.map_smul (ρ.symm e) q).trans ((hsm (ρ.symm e) (p1 q)).trans (by
                    change @SMul.smul E₂ X m₂.toSMul (ρ (ρ.symm e)) (p1 q) =
                      @SMul.smul E₂ X m₂.toSMul e (p1 q)
                    rw [ρ.apply_symm_apply]))
            let _ : Module E₂ X := m₂; let _ : Module E₂ Q := jQ2'
            let k1 := @LinearMap.ker E₁ E₁ Q X _ _ jQ1.toAddCommMonoid _ jQ2 m₁ (RingHom.id E₁) p1
            let k2 := @LinearMap.ker E₂ E₂ Q X _ _ jQ1.toAddCommMonoid _ jQ2' m₂
              (RingHom.id E₂) p2
            let mK1 : Module E₁ k2 :=
              { smul := fun e z => ⟨@SMul.smul E₁ Q jQ2.toSMul e z.1, k1.smul_mem e z.2⟩
                one_smul := fun z => Subtype.ext (one_smul E₁ z.1)
                mul_smul := fun a b z => Subtype.ext (mul_smul a b z.1)
                smul_zero := fun a => Subtype.ext (smul_zero a)
                smul_add := fun a u v => Subtype.ext (smul_add a u.1 v.1)
                add_smul := fun a b z => Subtype.ext (add_smul a b z.1)
                zero_smul := fun z => Subtype.ext (zero_smul E₁ z.1) }
            have hk1' : @HasProjDimLE E₁ _ k k2 _ mK1 := by
              have eq_tr : ∀ (r : ℕ) {U V : Type u} [AddCommGroup U] [AddCommGroup V]
                  [Module E₁ U] [Module E₁ V], (U ≃ₗ[E₁] V) →
                  HasProjDimLE E₁ r U → HasProjDimLE E₁ r V := by
                intro r; induction r with
                | zero =>
                  intro U V _ _ _ _ eq hU
                  refine Module.Projective.of_lifting_property fun {U' V'} _ _ _ _ f g hf => ?_
                  let _ : Module.Projective E₁ U := hU
                  rcases Module.projective_lifting_property f (g.comp eq.toLinearMap) hf with
                    ⟨l, hl⟩
                  exact ⟨l.comp eq.symm.toLinearMap, LinearMap.ext fun v => by
                    simpa using LinearMap.congr_fun hl (eq.symm v)⟩
                | succ r ihr =>
                  intro U V _ _ _ _ eq ⟨P, _, _, hP, f, hf, hkf⟩
                  refine ⟨P, inferInstance, inferInstance, hP, eq.toLinearMap.comp f,
                    eq.surjective.comp hf, ?_⟩
                  have hke : LinearMap.ker (eq.toLinearMap.comp f) = LinearMap.ker f := by
                    ext z; simp [LinearMap.mem_ker]
                  exact ihr (LinearEquiv.ofEq _ _ hke.symm) hkf
              let _ : Module E₁ k2 := mK1
              exact eq_tr k { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩
                              left_inv := fun _ => rfl, right_inv := fun _ => rfl
                              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } hk1
            exact ⟨Q, jQ1, jQ2', proj_tr ρ jQ2 jQ2' hsmQ hQ, p2, hp1,
              ih mK1 inferInstance (fun e z => Subtype.ext (hsmQ e z.1)) hk1'⟩
        exact ⟨fun ⟨n, h⟩ => ⟨n, fun N _ m₂ =>
            pd_tr re n (Module.compHom N re.toRingHom) m₂ (fun _ _ => rfl)
              (@h N _ (Module.compHom N re.toRingHom))⟩,
          fun ⟨n, h⟩ => ⟨n, fun N _ m₁ =>
            pd_tr re.symm n (Module.compHom N re.symm.toRingHom) m₁ (fun _ _ => rfl)
              (@h N _ (Module.compHom N re.symm.toRingHom))⟩⟩
      have hcd : ∀ d : ℤ, HasCartanDet K (Module.End R M) d ↔
          HasCartanDet K (Module.End S M) d := by
        have cd_imp : ∀ {E₁ E₂ : Type u} [Ring E₁] [Ring E₂] [Algebra K E₁] [Algebra K E₂]
            (ρ : E₁ ≃ₐ[K] E₂) (d : ℤ), HasCartanDet K E₁ d → HasCartanDet K E₂ d := by
          rintro E₁ E₂ _ _ _ _ ρ d ⟨r, e, M₁, he, hloc, hmax, hne, hsum, hdet⟩
          let e' : Fin r → E₂ := fun i => ρ (e i)
          have he' : ∀ i, IsIdempotentElem (e' i) := fun i => by
            change ρ (e i) * ρ (e i) = ρ (e i); rw [← map_mul, (he i).eq]
          let eqI : ∀ i, leftProjIdeal E₁ (e i) ≃ₗ[K] leftProjIdeal E₂ (e' i) := fun i =>
            { toFun := fun x => ⟨ρ x.1, by
                rcases x.2 with ⟨a, ha⟩
                exact ⟨ρ a, (map_mul ρ a (e i)).symm.trans (congrArg ρ ha)⟩⟩
              invFun := fun y => ⟨ρ.symm y.1, by
                rcases y.2 with ⟨b, hb⟩
                refine ⟨ρ.symm b, ?_⟩
                change ρ.symm b * e i = ρ.symm y.1
                rw [show e i = ρ.symm (e' i) from (ρ.symm_apply_apply _).symm, ← map_mul]
                exact congrArg ρ.symm hb⟩
              left_inv := fun x => Subtype.ext (ρ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (ρ.apply_symm_apply y.1)
              map_add' := fun _ _ => Subtype.ext (map_add ρ _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul ρ _ _) }
          let M' : ∀ i, Submodule E₂ (leftProjIdeal E₂ (e' i)) := fun i =>
            { carrier := {y | (eqI i).symm y ∈ M₁ i}
              add_mem' := fun {y₁ y₂} ha hb => by
                change (eqI i).symm (y₁ + y₂) ∈ M₁ i; rw [map_add]; exact (M₁ i).add_mem ha hb
              zero_mem' := by
                change (eqI i).symm 0 ∈ M₁ i; rw [map_zero]; exact (M₁ i).zero_mem
              smul_mem' := fun b y hy => by
                change (eqI i).symm (b • y) ∈ M₁ i
                rw [show (eqI i).symm (b • y) = ρ.symm b • (eqI i).symm y from
                  Subtype.ext (map_mul ρ.symm b y.1)]
                exact (M₁ i).smul_mem _ hy }
          refine ⟨r, e', M', he', fun i => ?_, fun i => ?_, fun i j h => ?_, ?_, ?_⟩
          · let rE : Module.End E₁ (leftProjIdeal E₁ (e i)) ≃+*
                Module.End E₂ (leftProjIdeal E₂ (e' i)) :=
              { toFun := fun f =>
                  { toFun := fun y => eqI i (f ((eqI i).symm y))
                    map_add' := fun _ _ => by simp
                    map_smul' := fun b y => Subtype.ext (by
                      have := congrArg Subtype.val (f.map_smul (ρ.symm b) ((eqI i).symm y))
                      have harg : (eqI i).symm (b • y) = ρ.symm b • (eqI i).symm y :=
                        Subtype.ext (map_mul ρ.symm b y.1)
                      change ρ (f ((eqI i).symm (b • y))).1 = b * ρ (f ((eqI i).symm y)).1
                      rw [harg, this]; change ρ (ρ.symm b * (f ((eqI i).symm y)).1) = _
                      rw [map_mul, ρ.apply_symm_apply]) }
                invFun := fun g =>
                  { toFun := fun x => (eqI i).symm (g (eqI i x))
                    map_add' := fun _ _ => by simp
                    map_smul' := fun a x => Subtype.ext (by
                      have harg : eqI i (a • x) = ρ a • eqI i x := Subtype.ext (map_mul ρ a x.1)
                      have := congrArg Subtype.val (g.map_smul (ρ a) (eqI i x))
                      change ρ.symm (g (eqI i (a • x))).1 = a * ρ.symm (g (eqI i x)).1
                      rw [harg, this]; change ρ.symm (ρ a * (g (eqI i x)).1) = _
                      rw [map_mul, ρ.symm_apply_apply]) }
                left_inv := fun f => LinearMap.ext fun x => by simp
                right_inv := fun g => LinearMap.ext fun y => by simp
                map_mul' := fun f₁ f₂ => LinearMap.ext fun y => by simp
                map_add' := fun f₁ f₂ => LinearMap.ext fun y => by simp }
            let _ := hloc i
            let _ : Nontrivial (Module.End E₂ (leftProjIdeal E₂ (e' i))) := rE.symm.nontrivial
            exact mkLocalRing_of_add_one fun {u v} huv => by
              have h1 : rE.symm u + rE.symm v = 1 := by
                rw [← map_add, huv, map_one]
              exact (IsLocalRing.isUnit_or_isUnit_of_add_one h1).imp
                (fun h => by simpa using h.map rE.toRingHom.toMonoidHom)
                (fun h => by simpa using h.map rE.toRingHom.toMonoidHom)
          · refine ⟨fun htop => (hmax i).1 (eq_top_iff.mpr fun x _ => by
                have : eqI i x ∈ M' i := htop ▸ Submodule.mem_top
                simpa [M'] using this),
              fun N hlt => eq_top_iff.mpr fun y _ => ?_⟩
            let N₁ : Submodule E₁ (leftProjIdeal E₁ (e i)) :=
              { carrier := {x | eqI i x ∈ N}
                add_mem' := fun ha hb => by change eqI i _ ∈ N; rw [map_add]; exact N.add_mem ha hb
                zero_mem' := by change eqI i 0 ∈ N; rw [map_zero]; exact N.zero_mem
                smul_mem' := fun a x hx => by
                  have : eqI i (a • x) = ρ a • eqI i x := Subtype.ext (map_mul ρ a x.1)
                  change eqI i (a • x) ∈ N; rw [this]; exact N.smul_mem _ hx }
            have hlt1 : M₁ i < N₁ := lt_of_le_of_ne
              (fun x hx => hlt.le (show (eqI i).symm (eqI i x) ∈ M₁ i by simpa using hx))
              fun heq => hlt.ne (le_antisymm hlt.le fun z hz => by
                have : (eqI i).symm z ∈ N₁ := by change eqI i _ ∈ N; simpa using hz
                rwa [← heq] at this)
            have : (eqI i).symm y ∈ N₁ := (hmax i).2 N₁ hlt1 ▸ Submodule.mem_top
            change eqI i ((eqI i).symm y) ∈ N at this; rwa [(eqI i).apply_symm_apply] at this
          · rcases h with ⟨iso⟩; refine hne i j ⟨{
              toFun := fun x => (eqI j).symm (iso (eqI i x))
              invFun := fun y => (eqI i).symm (iso.symm (eqI j y))
              left_inv := fun x => by simp
              right_inv := fun y => by simp
              map_add' := fun _ _ => by simp
              map_smul' := fun a x => by
                have : eqI i (a • x) = ρ a • eqI i x := Subtype.ext (map_mul ρ a x.1)
                change (eqI j).symm (iso (eqI i (a • x))) = _
                rw [this, iso.map_smul]
                exact Subtype.ext (by
                  change ρ.symm (ρ a * _) = _; rw [map_mul, ρ.symm_apply_apply]; rfl) }⟩
          · intro f hf hfloc
            have hf1 : IsIdempotentElem (ρ.symm f) := by
              change ρ.symm f * ρ.symm f = ρ.symm f; rw [← map_mul, hf.eq]
            let eqF : leftProjIdeal E₁ (ρ.symm f) ≃ₗ[K] leftProjIdeal E₂ f :=
              { toFun := fun x => ⟨ρ x.1, by
                  rcases x.2 with ⟨a, ha⟩
                  refine ⟨ρ a, ?_⟩
                  change ρ a * f = ρ x.1
                  exact (congrArg (ρ a * ·) (ρ.apply_symm_apply f).symm).trans
                    ((map_mul ρ a (ρ.symm f)).symm.trans (congrArg ρ ha))⟩
                invFun := fun y => ⟨ρ.symm y.1, by
                  rcases y.2 with ⟨b, hb⟩
                  exact ⟨ρ.symm b, (map_mul ρ.symm b f).symm.trans (congrArg ρ.symm hb)⟩⟩
                left_inv := fun x => Subtype.ext (ρ.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (ρ.apply_symm_apply y.1)
                map_add' := fun x₁ x₂ => Subtype.ext (map_add ρ x₁.1 x₂.1)
                map_smul' := fun c x => Subtype.ext (map_smul ρ c x.1) }
            let rF : Module.End E₂ (leftProjIdeal E₂ f) ≃+*
                Module.End E₁ (leftProjIdeal E₁ (ρ.symm f)) :=
              { toFun := fun g =>
                  { toFun := fun x => eqF.symm (g (eqF x))
                    map_add' := fun _ _ => by simp
                    map_smul' := fun a x => Subtype.ext (by
                      have h1 : eqF (a • x) = ρ a • eqF x := Subtype.ext (map_mul ρ a x.1)
                      have h2 := congrArg Subtype.val (g.map_smul (ρ a) (eqF x))
                      change ρ.symm (g (eqF (a • x))).1 = a * ρ.symm (g (eqF x)).1
                      rw [h1, h2]; change ρ.symm (ρ a * (g (eqF x)).1) = _
                      rw [map_mul, ρ.symm_apply_apply]) }
                invFun := fun g =>
                  { toFun := fun y => eqF (g (eqF.symm y))
                    map_add' := fun _ _ => by simp
                    map_smul' := fun b y => Subtype.ext (by
                      have h1 : eqF.symm (b • y) = ρ.symm b • eqF.symm y :=
                        Subtype.ext (map_mul ρ.symm b y.1)
                      have h2 := congrArg Subtype.val (g.map_smul (ρ.symm b) (eqF.symm y))
                      change ρ (g (eqF.symm (b • y))).1 = b * ρ (g (eqF.symm y)).1
                      rw [h1, h2]; change ρ (ρ.symm b * (g (eqF.symm y)).1) = _
                      rw [map_mul, ρ.apply_symm_apply]) }
                left_inv := fun _ => LinearMap.ext fun _ => by simp
                right_inv := fun _ => LinearMap.ext fun _ => by simp
                map_mul' := fun _ _ => LinearMap.ext fun _ => by simp
                map_add' := fun _ _ => LinearMap.ext fun _ => by simp }
            have hfl1 : IsLocalRing (Module.End E₁ (leftProjIdeal E₁ (ρ.symm f))) := by
              let _ : Nontrivial (Module.End E₁ (leftProjIdeal E₁ (ρ.symm f))) :=
                rF.symm.nontrivial
              let _ := hfloc
              refine mkLocalRing_of_add_one fun {u v} huv => ?_
              have h1 : rF.symm u + rF.symm v = 1 := by rw [← map_add, huv, map_one]
              exact (IsLocalRing.isUnit_or_isUnit_of_add_one h1).imp
                (fun h => by simpa using h.map rF.toRingHom.toMonoidHom)
                (fun h => by simpa using h.map rF.toRingHom.toMonoidHom)
            rcases hsum (ρ.symm f) hf1 hfl1 with ⟨i, ⟨iso⟩⟩
            exact ⟨i, ⟨{
              toFun := fun y => eqI i (iso (eqF.symm y))
              invFun := fun z => eqF (iso.symm ((eqI i).symm z))
              left_inv := fun y => by simp
              right_inv := fun z => by simp
              map_add' := fun _ _ => by simp
              map_smul' := fun b y => Subtype.ext (by
                have harg : eqF.symm (b • y) = ρ.symm b • eqF.symm y :=
                  Subtype.ext (map_mul ρ.symm b y.1)
                rw [show iso (eqF.symm (b • y)) = ρ.symm b • iso (eqF.symm y) by
                  rw [harg, iso.map_smul]]
                change ρ (ρ.symm b * (iso (eqF.symm y)).1) = b * ρ (iso (eqF.symm y)).1
                rw [map_mul, ρ.apply_symm_apply]) }⟩⟩
          · rw [← hdet]; refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
            simp only [Matrix.of_apply]
            refine congrArg Nat.cast (congrArg₂ (· / ·) ?_ ?_)
            · have e1 : (leftProjIdeal E₁ (e i) →ₗ[E₁] leftProjIdeal E₁ (e j)) ≃ₗ[K]
                  (leftProjIdeal E₂ (e' i) →ₗ[E₂] leftProjIdeal E₂ (e' j)) :=
                { toFun := fun f =>
                    { toFun := fun y => eqI j (f ((eqI i).symm y))
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun (b : E₂) y => Subtype.ext (by
                         have harg : (eqI i).symm (b • y) = ρ.symm b • (eqI i).symm y :=
                           Subtype.ext (map_mul ρ.symm b y.1)
                         have hf1 := congrArg Subtype.val (f.map_smul (ρ.symm b) ((eqI i).symm y))
                         change ρ (f ((eqI i).symm (b • y))).1 = b * ρ (f ((eqI i).symm y)).1
                         rw [harg, hf1]; change ρ (ρ.symm b * _) = _
                         rw [map_mul, ρ.apply_symm_apply]) }
                  invFun := fun g =>
                    { toFun := fun x => (eqI j).symm (g (eqI i x))
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun a x => Subtype.ext (by
                        have harg : eqI i (a • x) = ρ a • eqI i x := Subtype.ext (map_mul ρ a x.1)
                        have := congrArg Subtype.val (g.map_smul (ρ a) (eqI i x))
                        change ρ.symm (g (eqI i (a • x))).1 = a * ρ.symm (g (eqI i x)).1
                        rw [harg, this]; change ρ.symm (ρ a * _) = _
                        rw [map_mul, ρ.symm_apply_apply]) }
                  left_inv := fun _ => LinearMap.ext fun _ => Subtype.ext (by simp)
                  right_inv := fun _ => LinearMap.ext fun _ => Subtype.ext (by simp)
                  map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by simp [map_add])
                  map_smul' := fun _ _ => LinearMap.ext fun _ =>
                    Subtype.ext (by simp [map_smul]) }
              exact e1.symm.finrank_eq
            · exact (projQuotHom_finrank_eq ρ (e i) (e' i) (eqI i)
                (fun a x => Subtype.ext (map_mul ρ a x.1)) (M₁ i) (M' i)
                (fun _ => Iff.rfl)).symm
        exact fun d => ⟨cd_imp endEq d, cd_imp endEq.symm d⟩
      exact ⟨instS, instT, and_congr hf hgd, and_congr hf (hcd 1),
        and_congr hf (or_congr (hcd 1) (hcd (-1)))⟩
    exact ⟨fun hS M _ _ _ _ _ => by
        rcases tr M with ⟨iS, iT, h1, h2, _⟩; exact h1.trans ((@hS M _ _ iS iT _).trans h2.symm),
      fun hS M _ _ _ _ _ => by
        rcases tr M with ⟨iS, iT, h1, _, h3⟩; exact h1.trans ((@hS M _ _ iS iT _).trans h3.symm)⟩
  exact ⟨⟨(imp φ.symm).1, (imp φ).1⟩, ⟨(imp φ.symm).2, (imp φ).2⟩⟩

/-- Homomorphisms between uniserial modules `NakMod K d₁` (socle `i₁`) and `NakMod K d₂`
(socle `i₂`): basis shift maps `nakShiftHom` and exact `K`-dimension formula. -/
private def nakValidShift {e : ℕ} (he : 0 < e) (d₁ d₂ : ℕ) (i₁ i₂ : Fin e) (s : ℕ) : Prop :=
  s < d₁ ∧ s < d₂ ∧ nakShift he i₂ s = nakShift he i₁ (d₁ - 1)

private noncomputable def nakShiftHom (K : Type u) [Field K] {e L : ℕ} (he : 0 < e)
    {d₁ d₂ : ℕ} (h1 : d₁ ≤ L) (h2 : d₂ ≤ L) {i₁ i₂ : Fin e} (s : ℕ)
    (hs : nakValidShift he d₁ d₂ i₁ i₂ s) :
    let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
    let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
    NakMod K d₁ →ₗ[CyclicNakayamaAlgebra K e L] NakMod K d₂ := by
  let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
  let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
  let _ : Module K (NakMod K d₁) := Pi.module _ _ _
  let _ : Module K (NakMod K d₂) := Pi.module _ _ _
  let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
  let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
  let _ := nakModTower (K := K) (L := L) he d₁ h1 i₁
  let _ := nakModTower (K := K) (L := L) he d₂ h2 i₂
  let fn : (Fin d₁ → K) →ₗ[K] (Fin d₂ → K) :=
    { toFun := fun f t => if ht : t.1 ≤ s then f ⟨d₁ - 1 - (s - t.1), by have := hs.1; omega⟩ else 0
      map_add' := fun f g => by ext t; by_cases ht : t.1 ≤ s <;> simp [ht]
      map_smul' := fun c f => by ext t; dsimp; by_cases ht : t.1 ≤ s <;> simp [ht] }
  have hsh_eq : ∀ t ≤ s, nakShift he i₁ (d₁ - 1 - (s - t)) = nakShift he i₂ t := fun t ht => by
    have hadd : ∀ (i : Fin e) a b, nakShift he (nakShift he i a) b = nakShift he i (a + b) :=
      fun i a b => Fin.ext (by simp [nakShift, Nat.mod_add_mod, add_assoc])
    have h0 := hs.2.2
    rw [show s = t + (s - t) by omega, ← hadd,
      show d₁ - 1 = (d₁ - 1 - (s - t)) + (s - t) by have := hs.1; omega, ← hadd] at h0
    -- Cancel `+ (s - t) mod e`:
    have hmod : ∀ a b : Fin e, nakShift he a (s - t) = nakShift he b (s - t) → a = b := by
      intro a b hab; apply Fin.ext
      have hv := congrArg (fun z : Fin e => (z.1 + (e - (s - t) % e)) % e) hab
      dsimp [nakShift] at hv
      have hr := Nat.mod_lt (s - t) he
      have key : ∀ c : Fin e, ((c.1 + (s - t)) % e + (e - (s - t) % e)) % e = c.1 := fun c => by
        have hdm : e * ((s - t) / e) + (s - t) % e = s - t := Nat.div_add_mod (s - t) e
        rw [Nat.mod_add_mod, add_assoc,
          show s - t + (e - (s - t) % e) = e * ((s - t) / e + 1) by
            rw [mul_add, mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      rwa [key a, key b] at hv
    exact (hmod _ _ h0).symm
  have hcomm : ∀ a : CyclicNakayamaAlgebra K e L,
      fn.comp (nakActHom K he d₁ h1 i₁ a) = (nakActHom K he d₂ h2 i₂ a).comp fn := by
    let C : Subalgebra K (CyclicNakayamaAlgebra K e L) :=
      { carrier := {a | fn.comp (nakActHom K he d₁ h1 i₁ a) = (nakActHom K he d₂ h2 i₂ a).comp fn}
        mul_mem' := fun {a b} ha hb => by
          change fn.comp (nakActHom _ he _ _ _ (a * b)) = (nakActHom _ he _ _ _ (a * b)).comp fn
          let a1 := nakActHom K he d₁ h1 i₁ a; let b1 := nakActHom K he d₁ h1 i₁ b
          let a2 := nakActHom K he d₂ h2 i₂ a; let b2 := nakActHom K he d₂ h2 i₂ b
          have ha' : fn.comp a1 = a2.comp fn := ha; have hb' : fn.comp b1 = b2.comp fn := hb
          rw [map_mul, map_mul]; apply LinearMap.ext; intro f; apply funext; intro t
          change fn (a1 (b1 f)) t = a2 (b2 (fn f)) t
          rw [show fn (a1 (b1 f)) = a2 (fn (b1 f)) from LinearMap.congr_fun ha' (b1 f),
              show fn (b1 f) = b2 (fn f) from LinearMap.congr_fun hb' f]
        one_mem' := by change fn.comp (nakActHom _ _ _ _ _ 1) = _; rw [map_one, map_one]; rfl
        add_mem' := fun {a b} ha hb => by
          change fn.comp (nakActHom _ _ _ _ _ (a + b)) = _
          rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp]; exact congrArg₂ (· + ·)
            ha hb
        zero_mem' := by change fn.comp (nakActHom _ _ _ _ _ 0) = _; simp [map_zero]
        algebraMap_mem' := fun r => by
          ext f t; simp [AlgHom.commutes, Module.algebraMap_end_apply] }
    intro a; rcases RingQuot.mkAlgHom_surjective K _ a with ⟨x, rfl⟩
    refine FreeAlgebra.induction K (Fin e ⊕ Fin e)
      (fun r => by rw [AlgHom.commutes]; exact C.algebraMap_mem r)
      (fun g => ?_) (fun _ _ hx hy => by rw [map_mul]; exact C.mul_mem hx hy)
      (fun _ _ hx hy => by rw [map_add]; exact C.add_mem hx hy) x
    rcases g with j | j
    · ext f t; simp only [LinearMap.comp_apply, fn, LinearMap.coe_mk, AddHom.coe_mk, nakActHom,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      by_cases ht : t.1 ≤ s
      · simp [ht, hsh_eq t.1 ht]
      · simp [ht]
    · ext f t; simp only [LinearMap.comp_apply, fn, LinearMap.coe_mk, AddHom.coe_mk, nakActHom,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      by_cases ht : t.1 < s
      · have hle : t.1 ≤ s := le_of_lt ht
        have hle1 : t.1 + 1 ≤ s := ht
        have hd1 : d₁ - 1 - (s - t.1) + 1 < d₁ := by have := hs.1; omega
        have hd2 : t.1 + 1 < d₂ := by have := hs.2.1; omega
        simp only [hle, hle1, hd1, hd2, ↓reduceDIte, and_true, hsh_eq t.1 hle]
        by_cases hj : nakShift he i₂ t.1 = j
        · simp only [hj, ↓reduceDIte]
          exact congrArg _ (Fin.ext (by dsimp; have := hs.1; omega))
        · simp [hj]
      · by_cases heq : t.1 = s
        · have hd1 : ¬ d₁ - 1 - (s - t.1) + 1 < d₁ := by have := hs.1; omega
          have hn1 : ¬ t.1 + 1 ≤ s := by omega
          simp only [show t.1 ≤ s by omega, ↓reduceDIte, hd1, and_false]
          by_cases h2' : nakShift he i₂ t.1 = j ∧ t.1 + 1 < d₂ <;> simp [h2', hn1]
        · have hn0 : ¬ t.1 ≤ s := by omega
          have hn1 : ¬ t.1 + 1 ≤ s := by omega
          simp only [hn0, ↓reduceDIte]
          by_cases h2' : nakShift he i₂ t.1 = j ∧ t.1 + 1 < d₂ <;> simp [h2', hn1]
  exact LinearMap.mk ⟨fn, fn.map_add⟩ fun a f => LinearMap.congr_fun (hcomm a) f

/-- Exact evaluation isomorphism `Hom_A(NakMod d₁ i₁, NakMod d₂ i₂) ≃ₗ[K]
({s : Fin d₂ // nakValidShift he d₁ d₂ i₁ i₂ s.1} → K)` (for `1 ≤ d₁ ≤ L, d₂ ≤ L`). -/
private noncomputable def nakHomEquiv (K : Type u) [Field K] {e L : ℕ} (he : 0 < e)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (h1 : d₁ ≤ L) (h2 : d₂ ≤ L) (i₁ i₂ : Fin e) :
    let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
    let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
    let _ : Module K (NakMod K d₂) := Pi.module _ _ _
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
    let _ := nakModTower (K := K) (L := L) he d₂ h2 i₂
    (NakMod K d₁ →ₗ[CyclicNakayamaAlgebra K e L] NakMod K d₂) ≃ₗ[K]
      ({s : Fin d₂ // nakValidShift he d₁ d₂ i₁ i₂ s.1} → K) := by
  classical
  let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
  let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
  let _ : Module K (NakMod K d₁) := Pi.module _ _ _
  let _ : Module K (NakMod K d₂) := Pi.module _ _ _
  let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
  let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
  let _ := nakModTower (K := K) (L := L) he d₁ h1 i₁
  let _ := nakModTower (K := K) (L := L) he d₂ h2 i₂
  let top1 : NakMod K d₁ := fun t => if t.1 = d₁ - 1 then 1 else 0
  have hpath_act : ∀ {d : ℕ} (hd : d ≤ L) (i : Fin e) (k : ℕ) (j : Fin e) (f : Fin d → K)
      (t : Fin d), nakActHom K he d hd i (nakPath K e L k j) f t =
        if h : nakShift he i t.1 = j ∧ t.1 + k < d then f ⟨t.1 + k, h.2⟩ else 0 := by
    intro d hd i k; induction k with
    | zero => intro j f t; simp [nakPath, cyclicNakayamaPath, nakActHom,
        RingQuot.liftAlgHom_mkAlgHom_apply, t.2]
    | succ k ih =>
      intro j f t; rw [(nakAlgebra_rels K he).2.2.2.2.2.2.2, map_mul, Module.End.mul_apply]
      have ha : ∀ w : Fin d → K, nakActHom K he d hd i (nakArr K e L j) w t =
          if h : nakShift he i t.1 = j ∧ t.1 + 1 < d then w ⟨t.1 + 1, h.2⟩ else 0 :=
        fun _ => by simp [nakActHom, nakArr]
      rw [ha]
      by_cases h : nakShift he i t.1 = j ∧ t.1 + 1 < d
      · rw [dif_pos h, ih]
        have hnxt : nakShift he i (t.1 + 1) = nakShift he j 1 := Fin.ext (by
          have hjv : (i.1 + t.1) % e = j.1 := congrArg Fin.val h.1
          dsimp [nakShift]; rw [← add_assoc, ← Nat.mod_add_mod, hjv])
        by_cases hk : t.1 + (k + 1) < d
        · rw [dif_pos ⟨hnxt, by dsimp; omega⟩, dif_pos ⟨h.1, hk⟩]
          exact congrArg f (Fin.ext (by dsimp; omega))
        · rw [dif_neg (fun h' => hk (by have := h'.2; dsimp at this; omega)),
            dif_neg (fun h' => hk h'.2)]
      · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.1, by omega⟩)]
  have hgen1 : ∀ f : NakMod K d₁, f = ∑ r : Fin d₁,
      f r • (nakPath K e L (d₁ - 1 - r.1) (nakShift he i₁ r.1) • top1) := fun f => by
    ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change f t = ∑ r : Fin d₁, f r * nakActHom K he d₁ h1 i₁
      (nakPath K e L (d₁ - 1 - r.1) (nakShift he i₁ r.1)) top1 t
    rw [Finset.sum_eq_single t (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ t) h),
      hpath_act, dif_pos ⟨rfl, by omega⟩]
    · simp [top1, show t.1 + (d₁ - 1 - t.1) = d₁ - 1 by omega]
    · rw [hpath_act]; by_cases hc : nakShift he i₁ t.1 = nakShift he i₁ r.1 ∧
          t.1 + (d₁ - 1 - r.1) < d₁
      · rw [dif_pos hc]; have : t.1 + (d₁ - 1 - r.1) ≠ d₁ - 1 := by
          have := Fin.val_ne_of_ne hr; omega
        simp [top1, this]
      · simp [hc]
  have hsupp : ∀ (φ : NakMod K d₁ →ₗ[CyclicNakayamaAlgebra K e L] NakMod K d₂) (s : Fin d₂),
      φ top1 s ≠ 0 → nakValidShift he d₁ d₂ i₁ i₂ s.1 := fun φ s hne => by
    have hsh : nakShift he i₂ s.1 = nakShift he i₁ (d₁ - 1) := by
      have he1 : nakIdem K e L (nakShift he i₁ (d₁ - 1)) • top1 = top1 := by
        ext t; change nakActHom K he d₁ h1 i₁ (nakIdem K e L _) top1 t = top1 t
        simp only [nakActHom, nakIdem, RingQuot.liftAlgHom_mkAlgHom_apply,
          FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ht : t.1 = d₁ - 1 <;> simp [top1, ht]
      have := congrFun (φ.map_smul (nakIdem K e L (nakShift he i₁ (d₁ - 1))) top1) s
      rw [he1] at this
      have : nakActHom K he d₂ h2 i₂ (nakIdem K e L (nakShift he i₁ (d₁ - 1))) (φ top1) s =
          φ top1 s := this.symm
      simp only [nakActHom, nakIdem, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
      by_contra h; rw [if_neg h] at this; exact hne this.symm
    refine ⟨?_, s.2, hsh⟩
    by_contra hge
    let t₀ : Fin d₂ := ⟨s.1 - d₁, by omega⟩
    have hp0 : nakPath K e L d₁ (nakShift he i₂ t₀.1) • top1 = 0 := by
      ext t; change nakActHom K he d₁ h1 i₁ _ top1 t = 0
      rw [hpath_act]; exact dif_neg fun h => by omega
    have := congrFun (φ.map_smul (nakPath K e L d₁ (nakShift he i₂ t₀.1)) top1) t₀
    rw [hp0, map_zero] at this
    have : nakActHom K he d₂ h2 i₂ (nakPath K e L d₁ (nakShift he i₂ t₀.1)) (φ top1) t₀ = 0 :=
      this.symm
    rw [hpath_act, dif_pos ⟨rfl, by dsimp [t₀]; omega⟩] at this
    have hidx : (⟨t₀.1 + d₁, by dsimp [t₀]; omega⟩ : Fin d₂) = s :=
      Fin.ext (by dsimp [t₀]; omega)
    rw [hidx] at this; exact hne this
  exact
    { toFun := fun φ s => φ top1 s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ∑ s, c s • nakShiftHom K he h1 h2 s.1.1 s.2
      left_inv := fun φ => by
        have htop : (∑ s : {s : Fin d₂ // nakValidShift he d₁ d₂ i₁ i₂ s.1},
            φ top1 s.1 • nakShiftHom K he h1 h2 s.1.1 s.2) top1 = φ top1 := by
          ext t; simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply,
            smul_eq_mul]
          by_cases hv : nakValidShift he d₁ d₂ i₁ i₂ t.1
          · rw [Finset.sum_eq_single ⟨t, hv⟩ (fun s _ hs => ?_)
              (fun h => absurd (Finset.mem_univ _) h)]
            · change φ top1 t * (if ht : t.1 ≤ t.1 then top1 _ else 0) = φ top1 t
              simp [top1]
            · change φ top1 s.1 * (if ht : t.1 ≤ s.1.1 then top1 _ else 0) = 0
              by_cases ht : t.1 ≤ s.1.1
              · have hne : t.1 ≠ s.1.1 := fun h => hs (Subtype.ext (Fin.ext h.symm))
                rw [dif_pos ht]; simp [top1, show d₁ - 1 - (s.1.1 - t.1) ≠ d₁ - 1 by
                  have := s.2.1; omega]
              · simp [ht]
          · rw [Finset.sum_eq_zero fun s _ => ?_]
            · by_contra hne; exact hv (hsupp φ t (Ne.symm hne))
            · change φ top1 s.1 * (if ht : t.1 ≤ s.1.1 then top1 _ else 0) = 0
              by_cases ht : t.1 ≤ s.1.1
              · have hne : t.1 ≠ s.1.1 := fun h => hv (h ▸ s.2)
                rw [dif_pos ht]; simp [top1, show d₁ - 1 - (s.1.1 - t.1) ≠ d₁ - 1 by
                  have := s.2.1; omega]
              · simp [ht]
        apply LinearMap.ext; intro f
        conv_lhs => rw [hgen1 f]
        conv_rhs => rw [hgen1 f]
        simp only [map_sum, LinearMap.map_smul_of_tower, map_smul, htop]
      right_inv := fun c => by
        ext s; simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single s (fun s' _ hs' => ?_) (fun h => absurd (Finset.mem_univ s) h)]
        · change c s * (if ht : s.1.1 ≤ s.1.1 then top1 _ else 0) = c s; simp [top1]
        · change c s' * (if ht : s.1.1 ≤ s'.1.1 then top1 _ else 0) = 0
          by_cases ht : s.1.1 ≤ s'.1.1
          · have hne : s.1.1 ≠ s'.1.1 := fun h => hs' (Subtype.ext (Fin.ext h.symm))
            rw [dif_pos ht]; simp [top1, show d₁ - 1 - (s'.1.1 - s.1.1) ≠ d₁ - 1 by
              have := s'.2.1; omega]
          · simp [ht] }

/-- Local endomorphism algebra and pairwise non-isomorphism of `NakMod K d i` (`1 ≤ d ≤ L`). -/
private lemma nakMod_splitLocal_and_noniso (K : Type u) [Field K] {e L : ℕ} (he : 0 < e) :
    (∀ {d : ℕ} (_hd : 0 < d) (hdL : d ≤ L) (i : Fin e),
      let _ : AddCommGroup (NakMod K d) := Pi.addCommGroup
      let _ : Module K (NakMod K d) := Pi.module _ _ _
      let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d) := nakModInst he d hdL i
      let _ := nakModTower (K := K) (L := L) he d hdL i
      IsSplitLocalAlg K (Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d))) ∧
    (∀ {d₁ d₂ : ℕ} (_hd₁ : 0 < d₁) (_hd₂ : 0 < d₂) (h1 : d₁ ≤ L) (h2 : d₂ ≤ L) (i₁ i₂ : Fin e),
      let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
      let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
      let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
      let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
      Nonempty (NakMod K d₁ ≃ₗ[CyclicNakayamaAlgebra K e L] NakMod K d₂) →
        d₁ = d₂ ∧ i₁ = i₂) := by
  refine ⟨fun {d} hd hdL i => ?_, fun {d₁ d₂} hd₁ hd₂ h1 h2 i₁ i₂ ⟨iso⟩ => ?_⟩
  · let _ : AddCommGroup (NakMod K d) := Pi.addCommGroup
    let _ : Module K (NakMod K d) := Pi.module _ _ _
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d) := nakModInst he d hdL i
    let _ := nakModTower (K := K) (L := L) he d hdL i
    let topIdx : Fin d := ⟨d - 1, by omega⟩
    classical
    let eqH := nakHomEquiv K he hd hdL hdL i i
    -- Every endomorphism `φ` is upper-triangular on `Fin d` with constant diagonal `φ top1 topIdx`.
    have htri : ∀ (φ : Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d)) (f : Fin d → K)
        (t : Fin d), (∀ r : Fin d, t.1 ≤ r.1 → f r = 0) →
        (φ f t = 0) := fun φ f t hf => by
      have hrep : φ f t = ∑ s : {s : Fin d // nakValidShift he d d i i s.1},
          eqH φ s * nakShiftHom K he hdL hdL s.1.1 s.2 f t := by
        have := congrFun (LinearMap.congr_fun (eqH.left_inv φ).symm f) t
        simpa [eqH, nakHomEquiv, Finset.sum_apply] using this
      rw [hrep]; refine Finset.sum_eq_zero fun s _ => ?_
      change _ * (if ht : t.1 ≤ s.1.1 then f ⟨d - 1 - (s.1.1 - t.1), _⟩ else 0) = 0
      by_cases ht : t.1 ≤ s.1.1
      · rw [dif_pos ht, hf _ (by dsimp; have := s.2.1; omega), mul_zero]
      · simp [ht]
    have hdiag : ∀ (φ : Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d)),
        let c := eqH φ ⟨topIdx, ⟨by omega, by omega, rfl⟩⟩
        ∀ (f : Fin d → K) (t : Fin d), (∀ r : Fin d, t.1 < r.1 → f r = 0) →
          φ f t = c * f t := fun φ f t hf => by
      let sTop : {s : Fin d // nakValidShift he d d i i s.1} :=
        ⟨topIdx, ⟨by omega, by omega, rfl⟩⟩
      let c := eqH φ sTop
      have hrep : φ f t = ∑ s : {s : Fin d // nakValidShift he d d i i s.1},
          eqH φ s * nakShiftHom K he hdL hdL s.1.1 s.2 f t := by
        have := congrFun (LinearMap.congr_fun (eqH.left_inv φ).symm f) t
        simpa [eqH, nakHomEquiv, Finset.sum_apply] using this
      rw [hrep]
      rw [Finset.sum_eq_single sTop (fun s _ hs => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · change c * (if ht : t.1 ≤ d - 1 then f ⟨d - 1 - (d - 1 - t.1), _⟩ else 0) = c * f t
        rw [dif_pos (by omega)]; congr 2; apply Fin.ext; dsimp; omega
      · change _ * (if ht : t.1 ≤ s.1.1 then f ⟨d - 1 - (s.1.1 - t.1), _⟩ else 0) = 0
        by_cases ht : t.1 ≤ s.1.1
        · have hlt : s.1.1 < d - 1 := by
            have h1 : s.1.1 ≠ sTop.1.1 := fun h => hs (Subtype.ext (Fin.ext h))
            dsimp [sTop, topIdx] at h1; have := s.1.2; omega
          rw [dif_pos ht, hf _ (by dsimp; omega), mul_zero]
        · simp [ht]
    let ε : Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d) →ₐ[K] K :=
      { toFun := fun φ => eqH φ ⟨topIdx, ⟨by omega, by omega, rfl⟩⟩
        map_one' := by change (if d - 1 = d - 1 then (1 : K) else 0) = 1; simp
        map_mul' := fun φ₁ φ₂ => by
          let top1 : Fin d → K := fun t => if t.1 = d - 1 then 1 else 0
          change φ₁ (φ₂ top1) topIdx = (eqH φ₁ _) * (eqH φ₂ _)
          rw [hdiag φ₁ (φ₂ top1) topIdx fun r hr => by dsimp [topIdx] at hr; omega]; rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun r => by change r * (if d - 1 = d - 1 then (1 : K) else 0) = r; simp }
    have hnt : Nontrivial (Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d)) :=
      ⟨⟨1, 0, fun h => one_ne_zero (α := K) (by
        have := congrArg ε h; rwa [map_one, map_zero] at this)⟩⟩
    let Nsub : Submodule K (Module.End (CyclicNakayamaAlgebra K e L) (NakMod K d)) :=
      LinearMap.ker ε.toLinearMap
    refine ⟨hnt, Nsub,
      fun φ (hφ : ε φ = 0) ψ => ⟨show ε (φ * ψ) = 0 by rw [map_mul, hφ, zero_mul],
                                 show ε (ψ * φ) = 0 by rw [map_mul, hφ, mul_zero]⟩,
      fun φ (hφ : ε φ = 0) => ?_,
      fun φ => ⟨ε φ, show ε (φ - algebraMap K _ (ε φ)) = 0 by simp⟩⟩
    have hpow : ∀ k (f : Fin d → K) (t : Fin d), d ≤ t.1 + k → (φ ^ k) f t = 0 := by
      intro k; induction k with
      | zero => intro f t h; omega
      | succ k ih =>
        intro f t h; rw [pow_succ', Module.End.mul_apply]
        by_cases ht : t.1 + 1 = d
        · have := hdiag φ ((φ ^ k) f) t fun r hr => by omega
          change ε φ = 0 at hφ; rw [this]; change ε φ * _ = 0; rw [hφ, zero_mul]
        · have := hdiag φ ((φ ^ k) f) t fun r hr => ih f r (by omega)
          change ε φ = 0 at hφ; rw [this]; change ε φ * _ = 0; rw [hφ, zero_mul]
    exact ⟨d, LinearMap.ext fun f => funext fun t => hpow d f t (by omega)⟩
  · let _ : AddCommGroup (NakMod K d₁) := Pi.addCommGroup
    let _ : AddCommGroup (NakMod K d₂) := Pi.addCommGroup
    let _ : Module K (NakMod K d₁) := Pi.module _ _ _
    let _ : Module K (NakMod K d₂) := Pi.module _ _ _
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₁) := nakModInst he d₁ h1 i₁
    let _ : Module (CyclicNakayamaAlgebra K e L) (NakMod K d₂) := nakModInst he d₂ h2 i₂
    let _ := nakModTower (K := K) (L := L) he d₁ h1 i₁
    let _ := nakModTower (K := K) (L := L) he d₂ h2 i₂
    have isoK : (Fin d₁ → K) ≃ₗ[K] (Fin d₂ → K) :=
      { toFun := iso, invFun := iso.symm, map_add' := iso.map_add,
        map_smul' := fun c x => by rw [← algebraMap_smul (CyclicNakayamaAlgebra K e L) c x,
          iso.map_smul, algebraMap_smul]; rfl
        left_inv := iso.left_inv, right_inv := iso.right_inv }
    have hd : d₁ = d₂ := by simpa using LinearEquiv.finrank_eq isoK
    subst hd
    let v0 : Fin d₁ → K := fun t => if t.1 = 0 then 1 else 0
    have hv0 : iso v0 ≠ 0 := fun h =>
      one_ne_zero (α := K) (by
        simpa [v0] using congrFun (iso.injective (h.trans (map_zero _).symm)) ⟨0, hd₁⟩)
    -- `v0` is annihilated by all arrows `α_j` and fixed by `e_{i₁}`, so `iso v0` is supported at
    -- `t = 0` and `i₂ = i₁`.
    have hhi : ∀ t : Fin d₁, 0 < t.1 → iso v0 t = 0 := fun t ht => by
      let t' : Fin d₁ := ⟨t.1 - 1, by omega⟩
      have h0i := congrFun (iso.map_smul (nakArr K e L (nakShift he i₂ t'.1)) v0) t'
      have ha : (nakActHom K he d₁ h1 i₁ (nakArr K e L (nakShift he i₂ t'.1)) v0) = 0 := by
        ext r; simp only [nakActHom, nakArr, RingQuot.liftAlgHom_mkAlgHom_apply,
          FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs <;> simp [v0]
      have h1 : iso (nakActHom K he d₁ h1 i₁ (nakArr K e L (nakShift he i₂ t'.1)) v0) t' =
          (nakActHom K he d₁ h2 i₂ (nakArr K e L (nakShift he i₂ t'.1)) (iso v0)) t' := h0i
      rw [ha, map_zero] at h1
      have : (if h : nakShift he i₂ t'.1 = nakShift he i₂ t'.1 ∧ t'.1 + 1 < d₁ then
          iso v0 ⟨t'.1 + 1, h.2⟩ else 0) = 0 := by
        simpa [nakActHom, nakArr] using h1.symm
      rw [dif_pos ⟨rfl, by dsimp [t']; omega⟩] at this
      exact (congrArg (iso v0) (Fin.ext (by dsimp [t']; omega))).trans this
    have hz0 : iso v0 ⟨0, hd₁⟩ ≠ 0 := fun h0 => hv0 (funext fun t => by
      rcases Nat.eq_zero_or_pos t.1 with h | h
      · rwa [show t = ⟨0, hd₁⟩ from Fin.ext h]
      · exact hhi t h)
    have he1 : nakActHom K he d₁ h1 i₁ (nakIdem K e L i₁) v0 = v0 := by
      ext r; simp only [nakActHom, nakIdem, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hr : r.1 = 0
      · simp [v0, hr, nakShift, Nat.mod_eq_of_lt i₁.2]
      · simp [v0, hr]
    have this : iso (nakActHom K he d₁ h1 i₁ (nakIdem K e L i₁) v0) ⟨0, hd₁⟩ =
        (nakActHom K he d₁ h2 i₂ (nakIdem K e L i₁) (iso v0)) ⟨0, hd₁⟩ :=
      congrFun (iso.map_smul (nakIdem K e L i₁) v0) ⟨0, hd₁⟩
    rw [he1] at this
    have this : (if nakShift he i₂ 0 = i₁ then iso v0 ⟨0, hd₁⟩ else 0) = iso v0 ⟨0, hd₁⟩ := by
      simpa [nakActHom, nakIdem] using this.symm
    have hsi2 : nakShift he i₂ 0 = i₂ := Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i₂.2])
    rw [hsi2] at this
    refine ⟨rfl, ?_⟩; by_contra hne; rw [if_neg (Ne.symm hne)] at this; exact hz0 this.symm

/-- Complete indecomposable decomposition of every finite-dimensional module over
`CyclicNakayamaAlgebra K e L` (`e ≥ 1, L ≥ 1`) into copies of `NakMod K d i` (`1 ≤ d ≤ L`). -/
private lemma nakAlgebra_decomp (K : Type u) [Field K] {e : ℕ} (he : 0 < e) :
    ∀ (L : ℕ) (_ : 0 < L) (M : Type u) [AddCommGroup M] [Module K M]
      [Module (CyclicNakayamaAlgebra K e L) M]
      [IsScalarTower K (CyclicNakayamaAlgebra K e L) M] [FiniteDimensional K M],
      ∃ (N : ℕ) (ds : Fin N → {d : ℕ // 0 < d ∧ d ≤ L}) (is : Fin N → Fin e),
        let _ := fun a : Fin N => (Pi.addCommGroup : AddCommGroup (NakMod K (ds a).1))
        let _ := fun a : Fin N => nakModInst (K := K) (L := L) he (ds a).1 (ds a).2.2 (is a)
        Nonempty (M ≃ₗ[CyclicNakayamaAlgebra K e L] ∀ a : Fin N, NakMod K (ds a).1) := by
  intro L hL
  -- Strong induction on `L` + inner strong induction on `finrank K M`:
  induction L with
  | zero => omega
  | succ L ihL =>
    have dim_ind : ∀ (D : ℕ) (M : Type u) [AddCommGroup M] [Module K M]
        [Module (CyclicNakayamaAlgebra K e (L + 1)) M]
        [IsScalarTower K (CyclicNakayamaAlgebra K e (L + 1)) M] [FiniteDimensional K M],
        Module.finrank K M ≤ D →
        ∃ (N : ℕ) (ds : Fin N → {d : ℕ // 0 < d ∧ d ≤ L + 1}) (is : Fin N → Fin e),
          let _ := fun a : Fin N => (Pi.addCommGroup : AddCommGroup (NakMod K (ds a).1))
          let _ := fun a : Fin N => nakModInst (K := K) (L := L + 1) he (ds a).1 (ds a).2.2 (is a)
          Nonempty (M ≃ₗ[CyclicNakayamaAlgebra K e (L + 1)] ∀ a : Fin N, NakMod K (ds a).1) := by
      intro D; induction D with
      | zero =>
        intro M _ _ _ _ _ hD
        have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hD)
        let ds0 : Fin 0 → {d : ℕ // 0 < d ∧ d ≤ L + 1} := fun a => a.elim0
        let is0 : Fin 0 → Fin e := fun a => a.elim0
        let _ : ∀ a : Fin 0, Module (CyclicNakayamaAlgebra K e (L + 1)) (NakMod K (ds0 a).1) :=
          fun a => nakModInst he (ds0 a).1 (ds0 a).2.2 (is0 a)
        exact ⟨0, ds0, is0, ⟨{
          toFun := fun _ a => a.elim0, invFun := fun _ => 0
          map_add' := fun _ _ => funext fun a => a.elim0
          map_smul' := fun _ _ => funext fun a => a.elim0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => funext fun a => a.elim0 }⟩⟩
      | succ D ihD =>
        intro M _ _ _ _ _ hD
        rcases nakAlgebra_rels K (L := L + 1) he with
          ⟨hid, hor, hsum, has, hat, hnil, hp0, hps⟩
        by_cases htop : ∃ (i₀ : Fin e) (m : M), nakPath K e (L + 1) L i₀ • m ≠ 0
        · -- Split off a projective-injective summand `NakMod K (L + 1) i₀`.
          rcases htop with ⟨i₀, m₁, hm₁⟩
          let m₀ : M := nakIdem K e (L + 1) (nakShift he i₀ L) • m₁
          have hpath_tgt : ∀ k (i : Fin e),
              nakPath K e (L + 1) k i * nakIdem K e (L + 1) (nakShift he i k) =
                nakPath K e (L + 1) k i := fun k i => by
            simpa [hp0] using nakPath_mul (K := K) (L := L + 1) he k 0 i (nakShift he i k)
          have hm₀ : nakPath K e (L + 1) L i₀ • m₀ ≠ 0 := by
            dsimp [m₀]; rw [← mul_smul, hpath_tgt]; exact hm₁
          let _ : AddCommGroup (NakMod K (L + 1)) := Pi.addCommGroup
          let _ : Module K (NakMod K (L + 1)) := Pi.module _ _ _
          let _ : Module (CyclicNakayamaAlgebra K e (L + 1)) (NakMod K (L + 1)) :=
            nakModInst he (L + 1) le_rfl i₀
          let _ := nakModTower (K := K) (L := L + 1) he (L + 1) le_rfl i₀
          let ι : NakMod K (L + 1) →ₗ[CyclicNakayamaAlgebra K e (L + 1)] M :=
            { toFun := fun f =>
                ∑ t : Fin (L + 1), f t •
                  (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀)
              map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun a f => by
                let C : Subalgebra K (CyclicNakayamaAlgebra K e (L + 1)) :=
                  { carrier := {b | ∀ g : Fin (L + 1) → K,
                      (∑ t : Fin (L + 1), (nakActHom K he (L + 1) le_rfl i₀ b g t) •
                        (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀)) =
                      b • ∑ t : Fin (L + 1), g t •
                        (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀)}
                    mul_mem' := fun {b₁ b₂} h1 h2 g => by
                      change _ = (b₁ * b₂) • _
                      rw [map_mul, Module.End.mul_apply, h1, h2, mul_smul]
                    one_mem' := fun g => by
                      change _ = (1 : CyclicNakayamaAlgebra K e (L + 1)) • _; simp
                    add_mem' := fun {b₁ b₂} h1 h2 g => by
                      change (∑ t, (nakActHom _ he _ _ i₀ (b₁ + b₂) g t) • _) = (b₁ + b₂) • _
                      simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_smul,
                        Finset.sum_add_distrib]; rw [h1, h2]
                    zero_mem' := fun g => by simp
                    algebraMap_mem' := fun r g => by
                      simp [AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul,
                        Finset.smul_sum, mul_smul] }
                rcases RingQuot.mkAlgHom_surjective K _ a with ⟨x, rfl⟩
                exact FreeAlgebra.induction K (Fin e ⊕ Fin e)
                  (fun r => by rw [AlgHom.commutes]; exact C.algebraMap_mem r)
                  (fun gen g => by
                    rcases gen with j | j
                    · rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl fun t _ => ?_
                      change (nakActHom K he (L + 1) le_rfl i₀ (nakIdem K e (L + 1) j) g) t •
                        (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀) =
                        nakIdem K e (L + 1) j •
                          (g t • (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀))
                      have ha : (nakActHom K he (L + 1) le_rfl i₀ (nakIdem K e (L + 1) j) g) t =
                          if nakShift he i₀ t.1 = j then g t else 0 := by simp [nakActHom, nakIdem]
                      have hr : nakIdem K e (L + 1) j *
                          nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) =
                          if nakShift he i₀ t.1 = j then
                            nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) else 0 := by
                        rw [← hp0 j, nakPath_mul he, show nakShift he j 0 = j from
                          Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt j.2]), zero_add]
                        by_cases hj : nakShift he i₀ t.1 = j <;> simp [hj]
                      have hsm : nakIdem K e (L + 1) j •
                          (g t • (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀)) =
                          g t • ((nakIdem K e (L + 1) j *
                            nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1)) • m₀) := by
                        rw [smul_comm (nakIdem K e (L + 1) j) (g t), mul_smul]
                      rw [hsm, hr]; refine (congrArg (· • _) ha).trans ?_
                      by_cases hj : nakShift he i₀ t.1 = j <;> simp [hj]
                    · rw [Finset.smul_sum]
                      change _ = ∑ t : Fin (L + 1), nakArr K e (L + 1) j •
                        (g t • (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀))
                      simp_rw [smul_comm (nakArr K e (L + 1) j), ← mul_smul]
                      -- Reindex RHS `s = t + 1` (`s = 0` gives `nakPath (L + 1) = 0`.):
                      have harr_p : ∀ (s : Fin (L + 1)),
                          nakArr K e (L + 1) j *
                            nakPath K e (L + 1) (L - s.1) (nakShift he i₀ s.1) =
                          if s.1 > 0 ∧ nakShift he i₀ (s.1 - 1) = j then
                            nakPath K e (L + 1) (L - (s.1 - 1)) j else 0 := fun s => by
                        have h1 : nakArr K e (L + 1) j = nakPath K e (L + 1) 1 j := by
                          rw [hps 0 j, hp0, hat]
                        rw [h1, nakPath_mul he]
                        by_cases hsh : nakShift he i₀ s.1 = nakShift he j 1
                        · rw [if_pos hsh]
                          rcases Nat.eq_zero_or_pos s.1 with hs0 | hsp
                          · rw [hs0, Nat.sub_zero, add_comm 1 L, hnil, if_neg (by omega)]
                          · have hprev : nakShift he i₀ (s.1 - 1) = j := by
                              have hv := congrArg (fun z : Fin e => (z.1 + (e - 1)) % e) hsh
                              apply Fin.ext; dsimp [nakShift] at hv ⊢
                              rw [show i₀.1 + s.1 = i₀.1 + (s.1 - 1) + 1 by omega] at hv
                              have h1e : 1 + (e - 1) = e := by omega
                              rw [Nat.mod_add_mod, add_assoc, h1e, Nat.add_mod_right,
                                Nat.mod_add_mod, add_assoc, h1e, Nat.add_mod_right,
                                Nat.mod_eq_of_lt j.2] at hv
                              exact hv
                            rw [if_pos ⟨hsp, hprev⟩, show 1 + (L - s.1) = L - (s.1 - 1) by omega]
                        · rw [if_neg hsh, if_neg]; rintro ⟨hsp, rfl⟩; refine hsh (Fin.ext ?_)
                          dsimp [nakShift]
                          rw [Nat.mod_add_mod, show i₀.1 + (s.1 - 1) + 1 = i₀.1 + s.1 by omega]
                      simp_rw [harr_p]
                      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
                      have hlast : (nakActHom K he (L + 1) le_rfl i₀ (nakArr K e (L + 1) j) g
                          (Fin.last L)) = 0 := by simp [nakActHom, nakArr, Fin.last]
                      change (∑ t : Fin L, (nakActHom K he (L + 1) le_rfl i₀
                          (nakArr K e (L + 1) j) g t.castSucc) •
                            (nakPath K e (L + 1) (L - t.1) (nakShift he i₀ t.1) • m₀)) +
                        (nakActHom K he (L + 1) le_rfl i₀ (nakArr K e (L + 1) j) g
                          (Fin.last L)) •
                          (nakPath K e (L + 1) (L - L) (nakShift he i₀ L) • m₀) = _
                      rw [hlast, zero_smul, add_zero, if_neg (by simp), zero_smul, smul_zero,
                        zero_add]
                      refine Finset.sum_congr rfl fun t : Fin L => ?_
                      have ha : nakActHom K he (L + 1) le_rfl i₀ (nakArr K e (L + 1) j) g
                          t.castSucc =
                          if nakShift he i₀ t.1 = j then g t.succ else 0 := by
                        simp only [nakActHom, nakArr, RingQuot.liftAlgHom_mkAlgHom_apply,
                          FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
                          Fin.val_castSucc, show t.1 + 1 < L + 1 by omega, and_true]
                        split_ifs <;> rfl
                      rw [ha]
                      simp only [Fin.val_succ, Nat.succ_pos', true_and, Nat.add_sub_cancel]
                      by_cases hj : nakShift he i₀ t.1 = j <;> simp [hj])
                  (fun _ _ hx hy => by rw [map_mul]; exact C.mul_mem hx hy)
                  (fun _ _ hx hy => by rw [map_add]; exact C.add_mem hx hy) x f }
          -- Construct `K`-linear functional `μ : M →ₗ[K] K` with `μ (nakPath L i₀ • m₀) = 1`:
          have hex_mu : ∃ μ : M →ₗ[K] K, μ (nakPath K e (L + 1) L i₀ • m₀) = 1 := by
            have hnex : ¬ ∀ μ : Module.Dual K M, μ (nakPath K e (L + 1) L i₀ • m₀) = 0 :=
              fun h => hm₀ ((Module.forall_dual_apply_eq_zero_iff K _).mp h)
            by_contra hall
            exact hnex fun μ => Classical.byContradiction fun hne =>
              hall ⟨(μ (nakPath K e (L + 1) L i₀ • m₀))⁻¹ • μ, by simp [inv_mul_cancel₀ hne]⟩
          rcases hex_mu with ⟨μ, hμ⟩
          -- Co-induced `A`-linear map `ρ : M →ₗ[A] NakMod K (L + 1) i₀`, `(ρ m) t = μ (path t i₀
          -- • m)`:
          let ρ : M →ₗ[CyclicNakayamaAlgebra K e (L + 1)] NakMod K (L + 1) :=
            { toFun := fun m t => μ (nakPath K e (L + 1) t.1 i₀ • m)
              map_add' := fun _ _ => funext fun _ => by simp [smul_add]
              map_smul' := fun a m => by
                let C : Subalgebra K (CyclicNakayamaAlgebra K e (L + 1)) :=
                  { carrier := {b | ∀ x : M, (fun t : Fin (L + 1) =>
                      μ (nakPath K e (L + 1) t.1 i₀ • (b • x))) =
                      nakActHom K he (L + 1) le_rfl i₀ b
                        (fun t => μ (nakPath K e (L + 1) t.1 i₀ • x))}
                    mul_mem' := fun {b₁ b₂} h1 h2 x => by
                      rw [mul_smul, h1, h2, map_mul]; rfl
                    one_mem' := fun x => by simp
                    add_mem' := fun {b₁ b₂} h1 h2 x => by
                      ext t; simp [add_smul, congrFun (h1 x) t, congrFun (h2 x) t]
                    zero_mem' := fun x => by ext t; simp
                    algebraMap_mem' := fun r x => by
                      ext t; simp [AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul,
                        smul_comm _ r] }
                rcases RingQuot.mkAlgHom_surjective K _ a with ⟨z, rfl⟩
                refine (show RingQuot.mkAlgHom K (CyclicNakayamaRel K e (L + 1)) z ∈ C from
                  FreeAlgebra.induction K (Fin e ⊕ Fin e)
                  (fun r => by rw [AlgHom.commutes]; exact C.algebraMap_mem r)
                  (fun gen => fun x => by
                    ext t; rcases gen with j | j
                    · change μ (nakPath K e (L + 1) t.1 i₀ • (nakIdem K e (L + 1) j • x)) = _
                      rw [← mul_smul, ← hp0 j, nakPath_mul he, add_zero]
                      have ha : nakActHom K he (L + 1) le_rfl i₀ (nakIdem K e (L + 1) j)
                          (fun s => μ (nakPath K e (L + 1) s.1 i₀ • x)) t =
                          if nakShift he i₀ t.1 = j then μ (nakPath K e (L + 1) t.1 i₀ • x)
                          else 0 := by simp [nakActHom, nakIdem]
                      change _ = nakActHom K he (L + 1) le_rfl i₀ (nakIdem K e (L + 1) j)
                        (fun s => μ (nakPath K e (L + 1) s.1 i₀ • x)) t
                      rw [ha]; by_cases hj : nakShift he i₀ t.1 = j
                      · simp [hj]
                      · simp [hj, Ne.symm hj]
                    · have h1 : nakArr K e (L + 1) j = nakPath K e (L + 1) 1 j := by
                        rw [hps 0 j, hp0, hat]
                      have ha : nakActHom K he (L + 1) le_rfl i₀ (nakArr K e (L + 1) j)
                          (fun s => μ (nakPath K e (L + 1) s.1 i₀ • x)) t =
                          if h : nakShift he i₀ t.1 = j ∧ t.1 + 1 < L + 1 then
                            μ (nakPath K e (L + 1) (t.1 + 1) i₀ • x) else 0 := by
                        simp [nakActHom, nakArr]
                      change μ (_ • (nakArr K e (L + 1) j • x)) =
                        nakActHom _ _ _ _ _ (nakArr K e (L + 1) j) _ t
                      rw [← mul_smul, ha, h1, nakPath_mul he]
                      by_cases hj : nakShift he i₀ t.1 = j
                      · rw [if_pos hj.symm]
                        by_cases ht : t.1 + 1 < L + 1
                        · simp [hj, ht]
                        · have hte : t.1 + 1 = L + 1 := by omega
                          rw [dif_neg fun h' => ht h'.2, hte, hnil, zero_smul, map_zero]
                      · rw [if_neg (Ne.symm hj), zero_smul, map_zero, dif_neg (by simp [hj])])
                  (fun _ _ hx hy => by rw [map_mul]; exact C.mul_mem hx hy)
                  (fun _ _ hx hy => by rw [map_add]; exact C.add_mem hx hy) z) m }
          -- `ρ.comp ι` maps `top1` to a vector with top entry `1`, hence is a unit in the local
          -- endomorphism algebra `End_A(NakMod K (L + 1) i₀)`.
          have hunit : IsUnit (ρ.comp ι : Module.End _ (NakMod K (L + 1))) := by
            let top1 : Fin (L + 1) → K := fun t => if t.1 = L then 1 else 0
            have htop1 : (ρ.comp ι) top1 (Fin.last L) = 1 := by
              change μ (nakPath K e (L + 1) L i₀ • ι top1) = 1
              have hi : ι top1 = nakPath K e (L + 1) 0 (nakShift he i₀ L) • m₀ := by
                change (∑ t : Fin (L + 1), top1 t • _) = _
                rw [Finset.sum_eq_single (Fin.last L)
                  (fun t _ ht => by
                    rw [show top1 t = 0 from if_neg (Fin.val_ne_of_ne ht), zero_smul])
                  (fun h => absurd (Finset.mem_univ _) h)]; simp [top1, Fin.last]
              rw [hi, ← mul_smul, hp0, hpath_tgt, hμ]
            have hnotnil : ¬ IsNilpotent (ρ.comp ι : Module.End _ (NakMod K (L + 1))) := by
              have hpow1 : ∀ k, ((ρ.comp ι) ^ k) top1 (Fin.last L) = 1 := by
                intro k; induction k with
                | zero => simp [top1, Fin.last]
                | succ k ih =>
                  rw [pow_succ', Module.End.mul_apply]
                  -- `(ρ.comp ι) g (Fin.last L) = ((ρ.comp ι) top1 (Fin.last L)) * g (Fin.last L)`:
                  let g := ((ρ.comp ι) ^ k) top1
                  have hsplit : g = g (Fin.last L) • top1 +
                      (fun t => if t.1 < L then g t else 0) := by
                    ext t; by_cases ht : t.1 = L
                    · simp [top1, show t = Fin.last L from Fin.ext ht]
                    · simp [top1, ht, show t.1 < L by omega]
                  have hkill : (ρ.comp ι) (fun t => if t.1 < L then g t else 0) (Fin.last L) =
                    0 := by
                    change μ (nakPath K e (L + 1) L i₀ • ∑ t : Fin (L + 1), _) = 0
                    simp only [Finset.smul_sum, smul_comm (nakPath K e (L + 1) L i₀), ← mul_smul]
                    rw [Finset.sum_eq_zero (fun t _ => by
                      by_cases ht : t.1 < L
                      · rw [nakPath_mul he]; split_ifs
                        · have hge : ∀ c (j : Fin e), nakPath K e (L + 1) (c + (L + 1)) j = 0 := by
                            intro c; induction c with
                            | zero => intro j; simpa using hnil j
                            | succ c ihc => intro j; rw [Nat.succ_add, hps, ihc, mul_zero]
                          rw [show L + (L - t.1) = (L - t.1 - 1) + (L + 1) by omega,
                            hge, zero_smul, smul_zero]
                        · rw [zero_smul, smul_zero]
                      · simp [ht]), map_zero]
                  change (ρ.comp ι) g (Fin.last L) = 1
                  rw [hsplit, map_add, LinearMap.map_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                    smul_eq_mul, hkill, add_zero, show g (Fin.last L) = 1 from ih, htop1, one_mul]
              rintro ⟨k, hk⟩
              have := hpow1 k; rw [hk] at this; exact one_ne_zero (α := K) this.symm
            rcases ((nakMod_splitLocal_and_noniso K (L := L + 1) he).1 (Nat.succ_pos L)
              le_rfl i₀).2 with ⟨J, hJid, hJnil, hJsp⟩
            rcases hJsp (ρ.comp ι) with ⟨c, hc⟩
            have hc0 : c ≠ 0 := fun h0 => by
              rw [h0, map_zero, sub_zero] at hc; exact hnotnil (hJnil _ hc)
            have heq : (ρ.comp ι : Module.End _ (NakMod K (L + 1))) =
                algebraMap K _ c * (1 + algebraMap K _ c⁻¹ * (ρ.comp ι - algebraMap K _ c)) := by
              rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul,
                add_sub_cancel]
            rw [heq]; refine IsUnit.mul ⟨⟨algebraMap K _ c, algebraMap K _ c⁻¹,
              by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
              by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, rfl⟩ ?_
            have hn := hJnil _ (hJid _ hc (algebraMap K _ c⁻¹)).2
            rw [show (1 : Module.End _ _) + algebraMap K _ c⁻¹ * (ρ.comp ι - algebraMap K _ c) =
              1 - -(algebraMap K _ c⁻¹ * (ρ.comp ι - algebraMap K _ c)) by abel]
            exact isUnit_one_sub_of_nilp ((let ⟨k, hk⟩ := hn; ⟨k, by rw [neg_pow, hk, mul_zero]⟩))
          rcases hunit with ⟨u, hu⟩
          let ρ' : M →ₗ[CyclicNakayamaAlgebra K e (L + 1)] NakMod K (L + 1) :=
            (u.inv : Module.End _ (NakMod K (L + 1))).comp ρ
          have hret : ρ'.comp ι = LinearMap.id := by
            have : u.inv * (ρ.comp ι) = 1 := hu ▸ u.inv_val; exact this
          let splitEq : M ≃ₗ[CyclicNakayamaAlgebra K e (L + 1)]
              NakMod K (L + 1) × LinearMap.ker ρ' :=
            { toFun := fun m => (ρ' m, ⟨m - ι (ρ' m), by
                simp [LinearMap.mem_ker, ← LinearMap.comp_apply ρ' ι, hret]⟩)
              invFun := fun p => ι p.1 + p.2.1
              left_inv := fun m => by simp
              right_inv := fun ⟨f, k, hk⟩ => Prod.ext
                (by simp [map_add, show ρ' k = 0 from hk, ← LinearMap.comp_apply ρ' ι, hret])
                (Subtype.ext (by simp [map_add, show ρ' k = 0 from hk,
                  ← LinearMap.comp_apply ρ' ι, hret]))
              map_add' := fun m₁ m₂ => Prod.ext (map_add _ _ _) (Subtype.ext (by simp; abel))
              map_smul' := fun a m => Prod.ext (map_smul _ _ _)
                (Subtype.ext (by simp [smul_sub])) }
          let splitK : M ≃ₗ[K] (Fin (L + 1) → K) × (LinearMap.ker ρ').restrictScalars K :=
            { toFun := splitEq, invFun := splitEq.symm, map_add' := splitEq.map_add
              map_smul' := fun c m => by
                rw [← algebraMap_smul (CyclicNakayamaAlgebra K e (L + 1)) c m, splitEq.map_smul]
                exact Prod.ext (algebraMap_smul _ _ _) (Subtype.ext (algebraMap_smul _ _ _))
              left_inv := splitEq.left_inv, right_inv := splitEq.right_inv }
          have hfr : Module.finrank K M =
              (L + 1) + Module.finrank K (LinearMap.ker ρ') := by
            have := LinearEquiv.finrank_eq splitK
            rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at this; exact this
          let kerK : Submodule K M := (LinearMap.ker ρ').restrictScalars K
          have _ : FiniteDimensional K (LinearMap.ker ρ') :=
            inferInstanceAs (FiniteDimensional K kerK)
          rcases ihD (LinearMap.ker ρ') (by omega) with ⟨N', ds', is', ⟨eK⟩⟩
          let ds : Fin (N' + 1) → {d : ℕ // 0 < d ∧ d ≤ L + 1} :=
            Fin.cases ⟨L + 1, Nat.succ_pos L, le_rfl⟩ ds'
          let is : Fin (N' + 1) → Fin e := Fin.cases i₀ is'
          let _ := fun a : Fin N' => (Pi.addCommGroup : AddCommGroup (NakMod K (ds' a).1))
          let _ := fun a : Fin N' =>
            nakModInst (K := K) (L := L + 1) he (ds' a).1 (ds' a).2.2 (is' a)
          let _ := fun a : Fin (N' + 1) => (Pi.addCommGroup : AddCommGroup (NakMod K (ds a).1))
          let _ := fun a : Fin (N' + 1) =>
            nakModInst (K := K) (L := L + 1) he (ds a).1 (ds a).2.2 (is a)
          refine ⟨N' + 1, ds, is, ⟨splitEq.trans
            { toFun := fun p => Fin.cases p.1 (eK p.2)
              invFun := fun g => (g 0, eK.symm fun a => g a.succ)
              left_inv := fun ⟨u, v⟩ => Prod.ext rfl (eK.symm_apply_apply v)
              right_inv := fun g => funext fun a => Fin.cases rfl
                (fun b => congrFun (eK.apply_symm_apply (fun c => g c.succ)) b) a
              map_add' := fun p₁ p₂ => funext fun a => Fin.cases rfl
                (fun b => congrFun (eK.map_add p₁.2 p₂.2) b) a
              map_smul' := fun r p => funext fun a => Fin.cases rfl
                (fun b => by dsimp; rw [eK.map_smul]; rfl) a }⟩⟩
        · -- Every `nakPath L i` annihilates `M`: reduce to `L` (or semisimple `K^e` if `L = 0`).
          have hann : ∀ (i : Fin e) (m : M), nakPath K e (L + 1) L i • m = 0 := fun i m => by
            by_contra h; exact htop ⟨i, m, h⟩
          rcases Nat.eq_zero_or_pos L with rfl | hLpos
          · -- `L = 0`: `1 = ∑ e_i = 0` on `M`, so `M` is subsingleton.
            have h0 : ∀ m : M, m = 0 := fun m => by
              rw [← one_smul (CyclicNakayamaAlgebra K e 1) m, ← hsum, Finset.sum_smul]
              exact Finset.sum_eq_zero fun i _ => hann i m
            have : Subsingleton M := ⟨fun a b => by rw [h0 a, h0 b]⟩
            let ds0 : Fin 0 → {d : ℕ // 0 < d ∧ d ≤ 0 + 1} := fun a => a.elim0
            let is0 : Fin 0 → Fin e := fun a => a.elim0
            let _ : ∀ a : Fin 0, Module (CyclicNakayamaAlgebra K e (0 + 1))
              (NakMod K (ds0 a).1) := fun a => nakModInst he (ds0 a).1 (ds0 a).2.2 (is0 a)
            exact ⟨0, ds0, is0, ⟨{
              toFun := fun _ a => a.elim0, invFun := fun _ => 0
              map_add' := fun _ _ => funext fun a => a.elim0
              map_smul' := fun _ _ => funext fun a => a.elim0
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => funext fun a => a.elim0 }⟩⟩
          · -- `L ≥ 1`: `M` factors through the quotient `qHom : N_K(e, L + 1) →ₐ[K] N_K(e, L)`.
            let qHom : CyclicNakayamaAlgebra K e (L + 1) →ₐ[K] CyclicNakayamaAlgebra K e L :=
              RingQuot.liftAlgHom K ⟨RingQuot.mkAlgHom K (CyclicNakayamaRel K e L), by
                intro x y hr; induction hr with
                | idem i => exact nakRel_eq (CyclicNakayamaRel.idem i)
                | orth i j h => exact nakRel_eq (CyclicNakayamaRel.orth i j h)
                | sum_one => exact nakRel_eq CyclicNakayamaRel.sum_one
                | arrow_src i => exact nakRel_eq (CyclicNakayamaRel.arrow_src i)
                | arrow_tgt i h => exact nakRel_eq (.arrow_tgt i h)
                | nilp i =>
                  rw [show RingQuot.mkAlgHom K (CyclicNakayamaRel K e L)
                    (cyclicNakayamaPath K e (L + 1) i) = nakPath K e L (L + 1) i from rfl,
                    (nakAlgebra_rels K he).2.2.2.2.2.2.2 L i,
                    (nakAlgebra_rels K he).2.2.2.2.2.1, mul_zero, map_zero]⟩
            let actL : CyclicNakayamaAlgebra K e L →ₐ[K] Module.End K M :=
              RingQuot.liftAlgHom K
                ⟨(Algebra.lsmul K K M).comp
                  (RingQuot.mkAlgHom K (CyclicNakayamaRel K e (L + 1))), by
                  intro x y hr; induction hr with
                  | idem i => exact congrArg (Algebra.lsmul K K M) (nakRel_eq (.idem i))
                  | orth i j h => exact congrArg (Algebra.lsmul K K M) (nakRel_eq (.orth i j h))
                  | sum_one => exact congrArg (Algebra.lsmul K K M) (nakRel_eq .sum_one)
                  | arrow_src i => exact congrArg (Algebra.lsmul K K M) (nakRel_eq (.arrow_src i))
                  | arrow_tgt i h => exact congrArg (Algebra.lsmul K K M) (nakRel_eq (.arrow_tgt i
                    h))
                  | nilp i => ext m; simpa [nakPath] using hann i m⟩
            have hact_comp : ∀ r m, actL (qHom r) m = r • m := fun r m => by
              have heq : actL.comp qHom = Algebra.lsmul K K M := by
                apply RingQuot.ringQuot_ext'; ext g x
                simp [actL, qHom, Algebra.lsmul_coe]
              exact LinearMap.congr_fun (AlgHom.congr_fun heq r) m
            let mML : Module (CyclicNakayamaAlgebra K e L) M := Module.compHom M actL.toRingHom
            let _ : Module (CyclicNakayamaAlgebra K e L) M := mML
            have tML : IsScalarTower K (CyclicNakayamaAlgebra K e L) M :=
              IsScalarTower.of_algebraMap_smul fun c m => by
                change actL (algebraMap K _ c) m = c • m; rw [AlgHom.commutes]; rfl
            rcases @ihL hLpos M _ _ mML tML _ with ⟨N, ds, is, ⟨eL⟩⟩
            have hcompat : ∀ (d : ℕ) (hd : d ≤ L) (i : Fin e),
                (nakActHom K (L := L) he d hd i).comp qHom =
                  nakActHom K (L := L + 1) he d (by omega) i := fun d hd i => by
              apply RingQuot.ringQuot_ext'; ext (_ | _) f t <;>
                simp [nakActHom, qHom, RingQuot.liftAlgHom_mkAlgHom_apply]
            let ds1 : Fin N → {d : ℕ // 0 < d ∧ d ≤ L + 1} :=
              fun a => ⟨(ds a).1, (ds a).2.1, by have := (ds a).2.2; omega⟩
            let _ : ∀ a : Fin N, Module (CyclicNakayamaAlgebra K e L) (NakMod K (ds a).1) :=
              fun a => nakModInst he (ds a).1 (ds a).2.2 (is a)
            let _ : ∀ a : Fin N, Module (CyclicNakayamaAlgebra K e (L + 1)) (NakMod K (ds1 a).1) :=
              fun a => nakModInst he (ds1 a).1 (ds1 a).2.2 (is a)
            refine ⟨N, ds1, is, ⟨{
              toFun := eL, invFun := eL.symm, map_add' := eL.map_add
              left_inv := eL.left_inv, right_inv := eL.right_inv
              map_smul' := fun a m => by
                refine (congrArg eL (hact_comp a m).symm).trans
                  ((eL.map_smul (qHom a) m).trans
                    (funext fun b => funext fun t => by
                  exact congrFun (LinearMap.congr_fun (AlgHom.congr_fun
                    (hcompat _ (ds b).2.2 (is b)) a) (eL m b)) t)) }⟩⟩
    exact fun M _ _ _ _ _ => dim_ind (Module.finrank K M) M le_rfl

/-- Canonical `SplitStableTube K (CyclicNakayamaAlgebra K e (h + 1)) e h` for every `e ≥ 1, h ≥ 1`
over every field `K` (of arbitrary characteristic, without algebraic closure). -/
private lemma nakTube_cartanDet_eq_one (K : Type u) [Field K] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h)
    (dOf : Fin e ⊕ (Fin e × Fin h) → ℕ)
    (hd_eq : ∀ x, dOf x = match x with | Sum.inl _ => h + 1 | Sum.inr (_, l) => l.1 + 1)
    (iOf : Fin e ⊕ (Fin e × Fin h) → Fin e)
    (hi_eq : ∀ x, iOf x = match x with | Sum.inl i => i | Sum.inr (i, _) => i)
    (cfn0 : (Fin e ⊕ (Fin e × Fin h)) → (Fin e ⊕ (Fin e × Fin h)) → ℤ)
    (hcfn0 : ∀ x y, cfn0 x y =
      let _ := Classical.decPred fun s : Fin (dOf y) =>
        nakValidShift he (dOf x) (dOf y) (iOf x) (iOf y) s.1
      ((Finset.univ.filter fun s : Fin (dOf y) =>
        nakValidShift he (dOf x) (dOf y) (iOf x) (iOf y) s.1).card : ℤ)) :
    (Matrix.of cfn0).det = 1 := by
  have heqM : Matrix.of cfn0 = Matrix.of (fun x y : Fin e ⊕ (Fin e × Fin h) =>
      let d : Fin e ⊕ (Fin e × Fin h) → ℕ | Sum.inl _ => h + 1 | Sum.inr (_, l) => l.1 + 1
      let ix : Fin e ⊕ (Fin e × Fin h) → Fin e | Sum.inl i => i | Sum.inr (i, _) => i
      let _ := Classical.decPred fun s : Fin (d y) =>
        nakValidShift he (d x) (d y) (ix x) (ix y) s.1
      ((Finset.univ.filter fun s : Fin (d y) =>
        nakValidShift he (d x) (d y) (ix x) (ix y) s.1).card : ℤ)) := by
    ext x y; rw [Matrix.of_apply, Matrix.of_apply, hcfn0 x y]
    dsimp only; rw [hi_eq x, hi_eq y]
    revert x y; intro x y
    have hdx := hd_eq x; have hdy := hd_eq y
    generalize dOf x = dx at hdx; generalize dOf y = dy at hdy
    subst hdx hdy; congr 1
  rw [heqM]
  classical
  let A := CyclicNakayamaAlgebra K e (h + 1)
  let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ
    | Sum.inl _ => h + 1
    | Sum.inr u => u.2.1 + 1
  let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e
    | Sum.inl i => i
    | Sum.inr u => u.1
  have hd_pos : ∀ x, 0 < dOf x := by rintro (_ | _) <;> exact Nat.succ_pos _
  have hd_le : ∀ x, dOf x ≤ h + 1 := by
    rintro (_ | ⟨_, l⟩)
    · exact le_rfl
    · exact Nat.succ_le_succ (le_of_lt l.2)
  let instAG : ∀ x, AddCommGroup (NakMod K (dOf x)) := fun _ => Pi.addCommGroup
  let instMK : ∀ x, Module K (NakMod K (dOf x)) := fun _ => Pi.module _ _ _
  let instMA : ∀ x, Module A (NakMod K (dOf x)) := fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h),
      Module (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K (dOf x)) :=
    fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h), Module A (NakMod K (dOf x)) :=
    fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h),
      IsScalarTower K (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K (dOf x)) :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h), IsScalarTower K A (NakMod K (dOf x)) :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let instTw : ∀ x, @IsScalarTower K A (NakMod K (dOf x)) _ (instMA x).toSMul (instMK x).toSMul :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw
  -- Inclusion `F a : NakMod d i →ₗ[A] NakMod (d + a) i` and projection
  -- `G b : NakMod d i →ₗ[A] NakMod (d - b) (i + b)`, combined into
  -- `nakMove : NakMod d₁ i →ₗ[A] NakMod d₂ (nakShift he i b)` when `b ≤ d₁` and `d₁ ≤ d₂ + b`:
  -- Exact `finrank K (obj x →ₗ[A] obj y)` = count of valid shifts `s < dOf y`:
  classical
  let cfn : (Fin e ⊕ (Fin e × Fin h)) → (Fin e ⊕ (Fin e × Fin h)) → ℤ := fun x y =>
    (Module.finrank K (NakMod K (dOf x) →ₗ[A] NakMod K (dOf y)) : ℤ)
  have hcfn : ∀ x y, cfn x y =
      ((Finset.univ.filter fun s : Fin (dOf y) =>
        nakValidShift he (dOf x) (dOf y) (iOf x) (iOf y) s.1).card : ℤ) := fun x y => by
    dsimp [cfn]
    rw [LinearEquiv.finrank_eq (nakHomEquiv K he (hd_pos x) (hd_le x) (hd_le y) (iOf x) (iOf y)),
      Module.finrank_pi]; congr 1; exact Fintype.card_subtype _
  -- Pointwise AR / radical difference identities for `cfn`:
  let upObj : Fin e × Fin h → Fin e ⊕ (Fin e × Fin h) := fun ⟨i, l⟩ =>
    if hl : l.1 + 1 < h then Sum.inr (i, ⟨l.1 + 1, hl⟩) else Sum.inl i
  have hup_di : ∀ u : Fin e × Fin h, dOf (upObj u) = u.2.1 + 2 ∧ iOf (upObj u) = u.1 := by
    rintro ⟨i, l⟩; dsimp [upObj]
    by_cases hl : l.1 + 1 < h
    · simp [hl, dOf, iOf]
    · simp [hl, dOf, iOf]; omega
  -- Difference `cfn x (upObj (i', l)) - cfn x (Sum.inr (i', l))` counts `s = l + 1`.
  have hdiff_F : ∀ x (j : Fin e) (l : Fin h),
      cfn x (upObj (j, l)) - cfn x (Sum.inr (j, l)) =
        if l.1 + 1 < dOf x ∧ nakShift he j (l.1 + 1) = nakShift he (iOf x) (dOf x - 1)
        then 1 else 0 := fun x j l => by
    rw [hcfn x (upObj (j, l)), hcfn x (Sum.inr (j, l))]
    rcases hup_di (j, l) with ⟨hdu, hiu⟩
    have hsplit : (Finset.univ.filter fun s : Fin (dOf (upObj (j, l))) =>
        nakValidShift he (dOf x) (dOf (upObj (j, l))) (iOf x) (iOf (upObj (j, l))) s.1).card =
        (Finset.univ.filter fun s : Fin (l.1 + 1) =>
          nakValidShift he (dOf x) (l.1 + 1) (iOf x) j s.1).card +
        (if l.1 + 1 < dOf x ∧ nakShift he j (l.1 + 1) = nakShift he (iOf x) (dOf x - 1)
          then 1 else 0) := by
      let eqF : Fin (l.1 + 2) ≃ Fin (dOf (upObj (j, l))) := finCongr hdu.symm
      rw [show (Finset.univ.filter fun s : Fin (dOf (upObj (j, l))) =>
          nakValidShift he (dOf x) (dOf (upObj (j, l))) (iOf x) (iOf (upObj (j, l))) s.1).card =
          (Finset.univ.filter fun s : Fin (l.1 + 2) =>
            s.1 < dOf x ∧ nakShift he j s.1 = nakShift he (iOf x) (dOf x - 1)).card from
        Finset.card_bij (fun s _ => eqF.symm s)
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, nakValidShift, hiu] at hs ⊢
            exact ⟨hs.1, hs.2.2⟩)
          (fun _ _ _ _ h => eqF.symm.injective h)
          (fun s hs => ⟨eqF s, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, nakValidShift, hiu] at hs ⊢
            exact ⟨hs.1, (eqF s).2, hs.2⟩, eqF.symm_apply_apply s⟩)]
      have hsum : ∀ {n : ℕ} (P : ℕ → Prop) [DecidablePred P],
          (Finset.univ.filter fun s : Fin (n + 1) => P s.1).card =
            (Finset.univ.filter fun s : Fin n => P s.1).card + if P n then 1 else 0 := by
        intro n P _; simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc,
          Fin.val_last]
      have hs0 := hsum (n := l.1 + 1)
        (fun k => k < dOf x ∧ nakShift he j k = nakShift he (iOf x) (dOf x - 1))
      rw [hs0]; congr 1
      refine congrArg Finset.card (Finset.ext fun s => ?_)
      simp [nakValidShift]; omega
    change _ - ((Finset.univ.filter fun s : Fin (l.1 + 1) =>
      nakValidShift he (dOf x) (l.1 + 1) (iOf x) j s.1).card : ℤ) = _
    rw [hsplit]; push_cast; abel
  have hmesh_id : ∀ x (u : Fin e × Fin h),
      (∑ j : Fin e, cfn x (Sum.inl j) *
        (if u.2.1 + 1 = h ∧ (j.1 + 1) % e = u.1.1 then (-1 : ℤ) else 0)) +
      (∑ w : Fin e × Fin h, cfn x (Sum.inr w) * stableMeshMatrix e h u w) =
      if x = Sum.inr u then 1 else 0 := fun x ⟨i, l⟩ => by
    let im1 : Fin e := ⟨(i.1 + e - 1) % e, Nat.mod_lt _ he⟩
    have him1 : ∀ j : Fin e, (j.1 + 1) % e = i.1 ↔ j = im1 := fun j => by
      refine ⟨fun hj => Fin.ext ?_, fun h => ?_⟩
      · have h1 := congrArg (fun z => (z + (e - 1)) % e) hj
        dsimp only [im1] at h1 ⊢
        rw [show i.1 + e - 1 = i.1 + (e - 1) by omega, ← h1, Nat.mod_add_mod,
          show j.1 + 1 + (e - 1) = j.1 + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      · subst h; dsimp [im1]; rw [Nat.mod_add_mod, show i.1 + e - 1 + 1 = i.1 + e by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hsh_im1 : ∀ k, nakShift he im1 (k + 1) = nakShift he i k := fun k => Fin.ext (by
      dsimp [nakShift]; rw [← add_comm 1 k, ← add_assoc, ← Nat.mod_add_mod, (him1 im1).mpr rfl])
    -- Evaluate all 4 terms of `stableMeshMatrix` + `projCol`:
    simp only [stableMeshMatrix, Matrix.of_apply, him1]
    have hpj : (∑ j : Fin e, cfn x (Sum.inl j) *
        (if l.1 + 1 = h ∧ j = im1 then (-1 : ℤ) else 0)) =
        if l.1 + 1 = h then -cfn x (Sum.inl im1) else 0 := by
      by_cases hl : l.1 + 1 = h <;> simp [hl]
    have hw1 : (∑ w : Fin e × Fin h, cfn x (Sum.inr w) * (if w = (i, l) then 1 else 0)) =
        cfn x (Sum.inr (i, l)) := by simp
    have hw2 : (∑ w : Fin e × Fin h, cfn x (Sum.inr w) *
        (if w.1 = im1 ∧ w.2 = l then 1 else 0)) = cfn x (Sum.inr (im1, l)) := by
      rw [Finset.sum_eq_single (im1, l)
        (fun ⟨a, b⟩ _ h => by rw [if_neg (by rintro ⟨rfl, rfl⟩; exact h rfl), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hw3 : (∑ w : Fin e × Fin h, cfn x (Sum.inr w) *
        (if w.1 = im1 ∧ w.2.1 = l.1 + 1 then 1 else 0)) =
        if hl : l.1 + 1 < h then cfn x (Sum.inr (im1, ⟨l.1 + 1, hl⟩)) else 0 := by
      by_cases hl : l.1 + 1 < h
      · rw [dif_pos hl, Finset.sum_eq_single (im1, ⟨l.1 + 1, hl⟩)
          (fun ⟨a, b⟩ _ h => by rw [if_neg (by rintro ⟨rfl, hb⟩; exact h (Prod.ext rfl (Fin.ext
            hb))), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      · rw [dif_neg hl]; exact Finset.sum_eq_zero fun ⟨_, b⟩ _ => by simp; omega
    have hw4 : (∑ w : Fin e × Fin h, cfn x (Sum.inr w) *
        (if w.1 = i ∧ w.2.1 + 1 = l.1 then 1 else 0)) =
        if hl : 0 < l.1 then cfn x (Sum.inr (i, ⟨l.1 - 1, by omega⟩)) else 0 := by
      by_cases hl : 0 < l.1
      · rw [dif_pos hl, Finset.sum_eq_single (i, ⟨l.1 - 1, by omega⟩)
          (fun ⟨a, b⟩ _ h => by rw [if_neg (by
            rintro ⟨rfl, hb⟩
            exact h (Prod.ext rfl (Fin.ext (by dsimp at hb ⊢; omega)))), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]; simp [show l.1 - 1 + 1 = l.1 by omega]
      · rw [dif_neg hl]; exact Finset.sum_eq_zero fun ⟨_, b⟩ _ => by simp; omega
    have hexp : (∑ w : Fin e × Fin h, cfn x (Sum.inr w) *
        ((if w = (i, l) then (1 : ℤ) else 0) + (if w.1 = im1 ∧ w.2 = l then 1 else 0) -
         (if w.1 = im1 ∧ w.2.1 = l.1 + 1 then 1 else 0) -
         (if w.1 = i ∧ w.2.1 + 1 = l.1 then 1 else 0))) =
        cfn x (Sum.inr (i, l)) + cfn x (Sum.inr (im1, l)) -
        (if hl : l.1 + 1 < h then cfn x (Sum.inr (im1, ⟨l.1 + 1, hl⟩)) else 0) -
        (if hl : 0 < l.1 then cfn x (Sum.inr (i, ⟨l.1 - 1, by omega⟩)) else 0) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hw1, hw2, hw3, hw4]
    rw [hpj, hexp]
    have hcomb : (if l.1 + 1 = h then -cfn x (Sum.inl im1) else 0) +
        (cfn x (Sum.inr (i, l)) + cfn x (Sum.inr (im1, l)) -
          (if hl : l.1 + 1 < h then cfn x (Sum.inr (im1, ⟨l.1 + 1, hl⟩)) else 0) -
          (if hl : 0 < l.1 then cfn x (Sum.inr (i, ⟨l.1 - 1, by omega⟩)) else 0)) =
        (cfn x (Sum.inr (i, l)) -
          if hl : 0 < l.1 then cfn x (Sum.inr (i, ⟨l.1 - 1, by omega⟩)) else 0) -
        (cfn x (upObj (im1, l)) - cfn x (Sum.inr (im1, l))) := by
      dsimp [upObj]
      by_cases hl : l.1 + 1 < h
      · rw [if_neg (show l.1 + 1 ≠ h by omega), dif_pos hl, dif_pos hl]; abel
      · rw [if_pos (show l.1 + 1 = h by have := l.2; omega), dif_neg hl, dif_neg hl]; abel
    rw [hcomb, hdiff_F x im1 l, hsh_im1 l.1]
    have hfirst : cfn x (Sum.inr (i, l)) -
        (if hl : 0 < l.1 then cfn x (Sum.inr (i, ⟨l.1 - 1, by omega⟩)) else 0) =
        if l.1 < dOf x ∧ nakShift he i l.1 = nakShift he (iOf x) (dOf x - 1) then 1 else 0 := by
      by_cases hl : 0 < l.1
      · rw [dif_pos hl]
        have hd := hdiff_F x i ⟨l.1 - 1, by omega⟩
        have hup' : upObj (i, ⟨l.1 - 1, by omega⟩) = Sum.inr (i, l) := by
          dsimp [upObj]; rw [dif_pos (show l.1 - 1 + 1 < h by omega)]
          congr 2; apply Fin.ext; dsimp; omega
        rw [hup'] at hd; simpa [show l.1 - 1 + 1 = l.1 by omega] using hd
      · have hl0 : l.1 = 0 := by omega
        rw [dif_neg hl, sub_zero, hcfn x (Sum.inr (i, l))]
        have hd1 : dOf (Sum.inr (i, l)) = 1 := by simp [dOf, hl0]
        have hi1 : iOf (Sum.inr (i, l)) = i := rfl
        have hcard : (Finset.univ.filter fun s : Fin (dOf (Sum.inr (i, l))) =>
            nakValidShift he (dOf x) (dOf (Sum.inr (i, l))) (iOf x)
              (iOf (Sum.inr (i, l))) s.1).card =
            if nakShift he i 0 = nakShift he (iOf x) (dOf x - 1) then 1 else 0 := by
          have h1 : ∀ (d : ℕ), d = 1 → (Finset.univ.filter fun s : Fin d =>
              nakValidShift he (dOf x) d (iOf x) i s.1).card =
              if nakShift he i 0 = nakShift he (iOf x) (dOf x - 1) then 1 else 0 := by
            rintro _ rfl
            rw [Finset.card_filter, Fin.sum_univ_one]
            dsimp only [Fin.val_zero, nakValidShift]
            by_cases hs : nakShift he i 0 = nakShift he (iOf x) (dOf x - 1) <;>
              simp [hs, hd_pos x]
          exact h1 _ hd1
        rw [hcard, hl0]; have hne0 : dOf x ≠ 0 := Nat.ne_of_gt (hd_pos x)
        by_cases hs : nakShift he i 0 = nakShift he (iOf x) (dOf x - 1) <;> simp [hs, hne0]
    rw [hfirst]
    have hdx_iff : (dOf x = l.1 + 1 ∧ nakShift he i l.1 = nakShift he (iOf x) (dOf x - 1)) ↔
        x = Sum.inr (i, l) := by
      refine ⟨fun ⟨hd, hsh⟩ => ?_, fun hx => by subst hx; exact ⟨rfl, rfl⟩⟩
      rcases x with j | ⟨j, r⟩
      · dsimp [dOf] at hd; omega
      · dsimp [dOf, iOf] at hd hsh
        have hrl : r = l := Fin.ext (by omega)
        subst r
        have hij : j = i := by
          have hv := congrArg (fun z : Fin e => (z.1 + (e - l.1 % e)) % e) hsh
          apply Fin.ext; dsimp [nakShift] at hv
          have := Nat.mod_lt l.1 he
          have hcan : ∀ a : Fin e, ((a.1 + l.1) % e + (e - l.1 % e)) % e = a.1 := fun a => by
            have hd := Nat.div_add_mod l.1 e
            have h1 : e * (l.1 / e + 1) = e * (l.1 / e) + e := Nat.mul_succ e (l.1 / e)
            rw [Nat.mod_add_mod,
              show a.1 + l.1 + (e - l.1 % e) = a.1 + e * (l.1 / e + 1) by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
          rw [hcan i, hcan j] at hv; exact hv.symm
        rw [hij]
    by_cases hsh : nakShift he i l.1 = nakShift he (iOf x) (dOf x - 1)
    · by_cases heq : dOf x = l.1 + 1
      · have hx : x = Sum.inr (i, l) := hdx_iff.mp ⟨heq, hsh⟩
        rw [if_pos ⟨by omega, hsh⟩, if_neg fun h => by omega, if_pos hx]; abel
      · have hx : x ≠ Sum.inr (i, l) := fun h => heq (hdx_iff.mpr h).1
        have hiff : l.1 < dOf x ↔ l.1 + 1 < dOf x := by omega
        simp [hsh, hx, ← hiff]
    · have hx : x ≠ Sum.inr (i, l) := fun h => hsh (hdx_iff.mpr h).2
      simp [hsh, hx]
  -- Unimodularity `(Matrix.of cfn).det = 1` via exact right inverse `Mfull`:
  have hcdet : (Matrix.of cfn).det = 1 := by
    let ltop : Fin h := ⟨h - 1, by omega⟩
    let pCol : Fin e → Fin e × Fin h → ℤ := fun j u =>
      if u.2.1 + 1 = h ∧ (j.1 + 1) % e = u.1.1 then -1 else 0
    let Mfull : Matrix (Fin e ⊕ (Fin e × Fin h)) (Fin e ⊕ (Fin e × Fin h)) ℤ :=
      Matrix.fromBlocks 1 (Matrix.of pCol)
        (Matrix.of fun w j => if w = (j, ltop) then -1 else 0)
        (Matrix.of fun w u => stableMeshMatrix e h u w)
    have hinv : Matrix.of cfn * Mfull = 1 := by
      ext x y; rcases y with j | u
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Mfull, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
          mul_neg, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hup' : upObj (j, ltop) = Sum.inl j := by
          dsimp [upObj, ltop]; rw [dif_neg (by omega)]
        have hd := hdiff_F x j ltop
        rw [hup', show ltop.1 + 1 = h by dsimp [ltop]; omega] at hd
        have heq_lin : cfn x (Sum.inl j) + -cfn x (Sum.inr (j, ltop)) =
            cfn x (Sum.inl j) - cfn x (Sum.inr (j, ltop)) := by abel
        rw [heq_lin, hd]
        rcases x with i | ⟨i, l⟩
        · simp only [dOf, iOf, lt_add_iff_pos_right, Nat.one_pos, true_and, Nat.add_sub_cancel,
            Sum.inl.injEq]
          have : (nakShift he j h = nakShift he i h) ↔ i = j := by
            refine ⟨fun h1 => Fin.ext ?_, fun h1 => h1 ▸ rfl⟩
            have hv := congrArg (fun z : Fin e => (z.1 + (e - h % e)) % e) h1
            dsimp [nakShift] at hv; have := Nat.mod_lt h he
            have key : ∀ a : Fin e, ((a.1 + h) % e + (e - h % e)) % e = a.1 := fun a => by
              rw [Nat.mod_add_mod, add_assoc, Nat.add_mod a.1,
                show (h + (e - h % e)) % e = 0 by
                  rw [← Nat.mod_add_mod,
                    show h % e + (e - h % e) = e by omega, Nat.mod_self],
                add_zero, Nat.mod_mod, Nat.mod_eq_of_lt a.2]
            rw [key j, key i] at hv; exact hv.symm
          simp [this]
        · simp [dOf, show ¬ h < l.1 + 1 by omega]
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Mfull, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply]
        exact hmesh_id x u
    -- Compute `Mfull.det = 1` via block row elimination + upward row-sum telescoping `U * Z`:
    let E : Matrix (Fin e ⊕ (Fin e × Fin h)) (Fin e ⊕ (Fin e × Fin h)) ℤ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun w j => if w = (j, ltop) then 1 else 0) 1
    have hE : E.det = 1 := by simp [E, Matrix.det_fromBlocks_zero₁₂]
    let Z : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ := Matrix.of fun w u =>
      stableMeshMatrix e h u w + if w.2 = ltop then pCol w.1 u else 0
    have hEM : E * Mfull = Matrix.fromBlocks 1 (Matrix.of pCol) 0 Z := by
      ext x y; rcases x with i | w <;> rcases y with j | u
      · simp [E, Mfull, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [E, Mfull, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp only [E, Mfull, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h1 : w = (j, ltop)
        · subst h1; simp
        · simp [h1]
      · simp only [E, Mfull, Z, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hw : w.2 = ltop
        · rw [if_pos hw, Finset.sum_eq_single w.1
            (fun j _ hj => if_neg fun h => hj (congrArg Prod.fst h).symm)
            (fun h => absurd (Finset.mem_univ _) h),
            if_pos (show w = (w.1, ltop) from Prod.ext rfl hw), add_comm]
        · rw [if_neg hw, Finset.sum_eq_zero fun j _ => if_neg fun h => hw (congrArg Prod.snd h),
            zero_add, add_zero]
    -- Reindex `Fin e × Fin h` by `Fin (h * e)` (`l * e + i`) so `U` is upper unitriangular and
    -- `U * Z` is lower unitriangular.
    let ord : Fin e × Fin h ≃ Fin (h * e) :=
      (Equiv.prodComm _ _).trans finProdFinEquiv
    let U : Matrix (Fin e × Fin h) (Fin e × Fin h) ℤ :=
      Matrix.of fun w v => if v.1 = w.1 ∧ w.2.1 ≤ v.2.1 then 1 else 0
    have hU : U.det = 1 := by
      rw [← Matrix.det_submatrix_equiv_self ord.symm U]
      refine (Matrix.det_of_isUpperTriangular (M := U.submatrix ord.symm ord.symm)
        fun a b hab => ?_).trans
        (Finset.prod_eq_one fun a _ => by simp [U])
      have hlt : b.1 < a.1 := hab
      simp only [Matrix.submatrix_apply, U, Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have ha : a.1 = (ord.symm a).2.1 * e + (ord.symm a).1.1 := by
        have h0 := congrArg Fin.val (ord.apply_symm_apply a).symm
        have h3 : (ord (ord.symm a)).1 = (ord.symm a).1.1 + e * (ord.symm a).2.1 := rfl
        rw [← h0] at h3; linarith
      have hb : b.1 = (ord.symm b).2.1 * e + (ord.symm b).1.1 := by
        have h0 := congrArg Fin.val (ord.apply_symm_apply b).symm
        have h3 : (ord (ord.symm b)).1 = (ord.symm b).1.1 + e * (ord.symm b).2.1 := rfl
        rw [← h0] at h3; linarith
      have hmul : (ord.symm a).2.1 * e ≤ (ord.symm b).2.1 * e := Nat.mul_le_mul_right e h2
      rw [h1] at hb; omega
    have hUZ : (U * Z).det = 1 := by
      have hent : ∀ w u : Fin e × Fin h, (U * Z) w u =
          (if u = w then 1 else 0) -
          (if (w.1.1 + 1) % e = u.1.1 ∧ u.2.1 + 1 = w.2.1 then 1 else 0) := by
        rintro ⟨i, l⟩ ⟨j, r⟩
        have hsum_k : (U * Z) (i, l) (j, r) = ∑ k : Fin h,
            if l.1 ≤ k.1 then Z (i, k) (j, r) else 0 := by
          simp only [Matrix.mul_apply, U, Matrix.of_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun _ _ => by simp [hi'])
            (fun h => absurd (Finset.mem_univ i) h)]; simp
        rw [hsum_k]
        have hZ_val : ∀ k : Fin h, Z (i, k) (j, r) =
            ((if j = i ∧ k = r then 1 else 0) - (if j = i ∧ k.1 + 1 = r.1 then 1 else 0)) +
            ((if (i.1 + 1) % e = j.1 ∧ k = r ∧ r.1 + 1 < h then 1 else 0) -
             (if (i.1 + 1) % e = j.1 ∧ k.1 = r.1 + 1 then 1 else 0)) := fun k => by
          have hk2 := k.2; have hr2 := r.2
          have t1 : ((if (j, r) = (i, k) then (1 : ℤ) else 0) -
              (if j = i ∧ k.1 + 1 = r.1 then 1 else 0)) =
              ((if j = i ∧ k = r then 1 else 0) - (if j = i ∧ k.1 + 1 = r.1 then 1 else 0)) := by
            congr 1; by_cases h1 : j = i <;> by_cases h2 : k = r
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
            · simp [h1, h2]
            · simp [h1, h2]
          have t2 : ((if (i.1 + 1) % e = j.1 ∧ r = k then (1 : ℤ) else 0) +
              (if k = ltop then if r.1 + 1 = h ∧ (i.1 + 1) % e = j.1 then -1 else 0 else 0) -
              (if (i.1 + 1) % e = j.1 ∧ r.1 + 1 = k.1 then 1 else 0)) =
              ((if (i.1 + 1) % e = j.1 ∧ k = r ∧ r.1 + 1 < h then 1 else 0) -
               (if (i.1 + 1) % e = j.1 ∧ k.1 = r.1 + 1 then 1 else 0)) := by
            by_cases hij : (i.1 + 1) % e = j.1
            · simp only [hij, true_and, and_true, ltop, Fin.ext_iff]
              by_cases hkr : k.1 = r.1
              · by_cases hrh : r.1 + 1 < h <;>
                  (simp only [hkr, show ¬ r.1 + 1 = r.1 by omega, show ¬ r.1 = r.1 + 1 by omega,
                    true_and, hrh, ↓reduceIte]; split_ifs <;> omega)
              · have hne : ¬ r.1 = k.1 := fun h => hkr h.symm
                simp only [hkr, hne, false_and, ↓reduceIte]; split_ifs <;> omega
            · simp [hij]
          have hZe : Z (i, k) (j, r) =
              ((if (j, r) = (i, k) then (1 : ℤ) else 0) -
                (if j = i ∧ k.1 + 1 = r.1 then 1 else 0)) +
              ((if (i.1 + 1) % e = j.1 ∧ r = k then 1 else 0) +
                (if k = ltop then if r.1 + 1 = h ∧ (i.1 + 1) % e = j.1 then -1 else 0 else 0) -
                (if (i.1 + 1) % e = j.1 ∧ r.1 + 1 = k.1 then 1 else 0)) := by
            dsimp only [Z, stableMeshMatrix, pCol, Matrix.of_apply]
            have hrl : (r.1 + 1 = h) ↔ (ltop = r) :=
              ⟨fun hr => Fin.ext (by dsimp [ltop]; omega),
               fun hr => by rw [← hr]; dsimp [ltop]; omega⟩
            have hp1 : ((i, k) = (j, r)) ↔ ((j, r) = (i, k)) := eq_comm
            have hp2 : ((i, ltop) = (j, r)) ↔ ((j, r) = (i, ltop)) := eq_comm
            have hp3 : (k = r) ↔ (r = k) := eq_comm
            have hp4 : (ltop = r) ↔ (r = ltop) := eq_comm
            have hs1 : (k.1 = r.1 + 1) ↔ (r.1 + 1 = k.1) := eq_comm
            have hs2 : (ltop.1 = r.1 + 1) ↔ (r.1 + 1 = ltop.1) := eq_comm
            have hi1 : (i = j) ↔ (j = i) := eq_comm
            by_cases hk : k = ltop
            · subst hk
              simp only [↓reduceIte, hrl, hp2, hp4, hs2, hi1]
              by_cases hc1 : (i.1 + 1) % e = j.1 <;> by_cases hc2 : r = ltop <;>
                simp [hc1, hc2]
              omega
            · simp only [hk, ↓reduceIte, hp1, hp3, hs1, hi1]
              by_cases hc1 : j = i <;> by_cases hc2 : (i.1 + 1) % e = j.1 <;>
                simp [hc1, hc2] <;> omega
          rw [hZe, t1, t2]
        have hsplit4 : ∀ k : Fin h, (if l.1 ≤ k.1 then Z (i, k) (j, r) else 0) =
            ((if l.1 ≤ k.1 then if j = i ∧ k = r then (1 : ℤ) else 0 else 0) -
             (if l.1 ≤ k.1 then if j = i ∧ k.1 + 1 = r.1 then 1 else 0 else 0)) +
            ((if l.1 ≤ k.1 then if (i.1 + 1) % e = j.1 ∧ k = r ∧ r.1 + 1 < h
                then 1 else 0 else 0) -
             (if l.1 ≤ k.1 then if (i.1 + 1) % e = j.1 ∧ k.1 = r.1 + 1
                then 1 else 0 else 0)) := fun k => by rw [hZ_val]; split_ifs <;> omega
        simp_rw [hsplit4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : (∑ k : Fin h, if l.1 ≤ k.1 then if j = i ∧ k = r then (1 : ℤ) else 0 else 0) =
            if j = i ∧ l.1 ≤ r.1 then 1 else 0 := by
          rw [Finset.sum_eq_single r (fun k _ hk => by
              by_cases h1 : l.1 ≤ k.1 <;> by_cases h2 : j = i ∧ k = r
              · exact absurd h2.2 hk
              · simp [h1, h2]
              · simp [h1]
              · simp [h1])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h1 : j = i <;> by_cases h2 : l.1 ≤ r.1 <;> simp [h1, h2]
        have s2 : (∑ k : Fin h, if l.1 ≤ k.1 then if j = i ∧ k.1 + 1 = r.1 then (1 : ℤ) else 0
              else 0) = if j = i ∧ l.1 + 1 ≤ r.1 then 1 else 0 := by
          by_cases hr0 : l.1 + 1 ≤ r.1
          · let km : Fin h := ⟨r.1 - 1, by omega⟩
            rw [Finset.sum_eq_single km (fun k _ hk => by
                split_ifs with h1 h2
                · exact absurd (Fin.ext (by dsimp [km]; omega) : k = km) hk
                · rfl
                · rfl) (fun h => absurd (Finset.mem_univ _) h)]
            have h1 : l.1 ≤ km.1 := by dsimp [km]; omega
            have h2 : km.1 + 1 = r.1 := by dsimp [km]; omega
            by_cases hj : j = i <;> simp [hj, hr0, h1, h2]
          · rw [if_neg fun h => hr0 h.2]
            exact Finset.sum_eq_zero fun k _ => by split_ifs <;> [omega; rfl; rfl]
        have s3 : (∑ k : Fin h, if l.1 ≤ k.1 then
              if (i.1 + 1) % e = j.1 ∧ k = r ∧ r.1 + 1 < h then (1 : ℤ) else 0 else 0) =
            if (i.1 + 1) % e = j.1 ∧ l.1 ≤ r.1 ∧ r.1 + 1 < h then 1 else 0 := by
          rw [Finset.sum_eq_single r (fun k _ hk => by
              by_cases h1 : l.1 ≤ k.1 <;> by_cases h2 : (i.1 + 1) % e = j.1 ∧ k = r ∧ r.1 + 1 < h
              · exact absurd h2.2.1 hk
              · simp [h1, h2]
              · simp [h1]
              · simp [h1])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h1 : (i.1 + 1) % e = j.1 <;> by_cases h2 : l.1 ≤ r.1 <;>
            by_cases h3 : r.1 + 1 < h <;> simp [h1, h2, h3]
        have s4 : (∑ k : Fin h, if l.1 ≤ k.1 then
              if (i.1 + 1) % e = j.1 ∧ k.1 = r.1 + 1 then (1 : ℤ) else 0 else 0) =
            if (i.1 + 1) % e = j.1 ∧ l.1 ≤ r.1 + 1 ∧ r.1 + 1 < h then 1 else 0 := by
          by_cases hrh : r.1 + 1 < h
          · let kp : Fin h := ⟨r.1 + 1, hrh⟩
            rw [Finset.sum_eq_single kp (fun k _ hk => by
                split_ifs with h1 h2
                · exact absurd (Fin.ext h2.2 : k = kp) hk
                · rfl
                · rfl) (fun h => absurd (Finset.mem_univ _) h)]
            by_cases h1 : (i.1 + 1) % e = j.1 <;> by_cases h2 : l.1 ≤ r.1 + 1 <;>
              simp [kp, h1, h2, hrh]
          · rw [if_neg fun h => hrh h.2.2]
            exact Finset.sum_eq_zero fun k _ => by
              have := k.2; split_ifs <;> [omega; rfl; rfl]
        rw [s1, s2, s3, s4]
        simp only [Prod.ext_iff, Fin.ext_iff]
        have := r.2; have := l.2
        by_cases hji : j = i <;> by_cases hij : (i.1 + 1) % e = j.1 <;>
          (simp only [hji, hij, true_and, false_and, ↓reduceIte]; split_ifs <;> omega)
      rw [← Matrix.det_submatrix_equiv_self ord.symm (U * Z)]
      refine (Matrix.det_of_isLowerTriangular (M := (U * Z).submatrix ord.symm ord.symm)
        fun a b hab => ?_).trans
        (Finset.prod_eq_one fun a _ => by simp [hent])
      have hlt : a.1 < b.1 := hab
      have ha : a.1 = (ord.symm a).2.1 * e + (ord.symm a).1.1 := by
        have h0 := congrArg Fin.val (ord.apply_symm_apply a).symm
        have h3 : (ord (ord.symm a)).1 = (ord.symm a).1.1 + e * (ord.symm a).2.1 := rfl
        rw [← h0] at h3; linarith
      have hb : b.1 = (ord.symm b).2.1 * e + (ord.symm b).1.1 := by
        have h0 := congrArg Fin.val (ord.apply_symm_apply b).symm
        have h3 : (ord (ord.symm b)).1 = (ord.symm b).1.1 + e * (ord.symm b).2.1 := rfl
        rw [← h0] at h3; linarith
      have hne : ord.symm b ≠ ord.symm a := fun h =>
        ne_of_lt hlt (congrArg Fin.val (ord.symm.injective h.symm))
      rw [Matrix.submatrix_apply, hent, if_neg hne, zero_sub, neg_eq_zero, if_neg]
      rintro ⟨_, h2⟩
      have hmul :=
        Nat.mul_le_mul_right e (show (ord.symm b).2.1 + 1 ≤ (ord.symm a).2.1 by omega)
      rw [add_mul, one_mul] at hmul
      have := (ord.symm a).1.2; have := (ord.symm b).1.2; omega
    have hZ : Z.det = 1 := by rwa [Matrix.det_mul, hU, one_mul] at hUZ
    have hMf : Mfull.det = 1 := by
      have := congrArg Matrix.det hEM
      rwa [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
        hZ] at this
    have := congrArg Matrix.det hinv
    rwa [Matrix.det_mul, hMf, mul_one, Matrix.det_one] at this
  rw [← hcdet]; refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, hcfn x y]
  cases x <;> cases y <;>
    exact congrArg (fun n : ℕ => (n : ℤ)) (congrArg Finset.card
      (Finset.filter_congr fun s _ => by simp only [dOf, iOf]))

private lemma nakHom_top_eq_zero (K : Type u) [Field K] {e h d₁ d₂ : ℕ}
    (he : 0 < e) (hd₁ : 0 < d₁) (hl₁ : d₁ ≤ h + 1) (hl₂ : d₂ ≤ h + 1) (i₁ i₂ : Fin e) :
    let _ : Module (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K d₁) := nakModInst he d₁ hl₁ i₁
    let _ : Module (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K d₂) := nakModInst he d₂ hl₂ i₂
    ∀ (g : NakMod K d₁ →ₗ[CyclicNakayamaAlgebra K e (h + 1)] NakMod K d₂),
      ¬ Function.Bijective g →
      ∀ (s : {s : Fin d₂ // nakValidShift he d₁ d₂ i₁ i₂ s.1}),
        s.1.1 + 1 = d₁ → s.1.1 + 1 = d₂ →
        nakHomEquiv K he hd₁ hl₁ hl₂ i₁ i₂ g s = 0 := by
  classical
  intro _ _ g hnb s hsx hsy
  let _ : IsScalarTower K (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K d₁) :=
    nakModTower he d₁ hl₁ i₁
  let _ : IsScalarTower K (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K d₂) :=
    nakModTower he d₂ hl₂ i₂
  let eXY := nakHomEquiv K he hd₁ hl₁ hl₂ i₁ i₂
  by_contra hcs
  have hinj : Function.Injective (eXY.symm (eXY g)) := fun f₁ f₂ hf => by
    have hd : eXY.symm (eXY g) (f₁ - f₂) = 0 := by rw [map_sub, hf, sub_self]
    set f := f₁ - f₂
    suffices hall : ∀ k < d₁, f ⟨s.1.1 - k, by omega⟩ = 0 by
      refine sub_eq_zero.mp (funext fun t => ?_)
      have := t.2
      exact (congrArg f (Fin.ext (show t.1 = s.1.1 - (s.1.1 - t.1) by omega))).trans
        (hall (s.1.1 - t.1) (by omega))
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have ht : (∑ b : {b : Fin d₂ // nakValidShift he d₁ d₂ i₁ i₂ b.1},
          eXY g b * (if hle : s.1.1 - k ≤ b.1.1 then
            f ⟨d₁ - 1 - (b.1.1 - (s.1.1 - k)), by have := b.2.1; omega⟩ else 0)) = 0 := by
        have h0 := congrFun hd ⟨s.1.1 - k, by omega⟩
        change (∑ b, eXY g b • nakShiftHom K he hl₁ hl₂ b.1.1 b.2) f ⟨s.1.1 - k, _⟩ = 0 at h0
        simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, nakShiftHom, LinearMap.coe_mk, AddHom.coe_mk] using h0
      rw [Finset.sum_eq_single s (fun b _ hb => by
          by_cases hle : s.1.1 - k ≤ b.1.1
          · have hblt : b.1.1 < s.1.1 := lt_of_le_of_ne (by have := b.1.2; omega)
              fun he' => hb (Subtype.ext (Fin.ext he'))
            rw [dif_pos hle]
            have hz : f ⟨d₁ - 1 - (b.1.1 - (s.1.1 - k)), by have := b.2.1; omega⟩ = 0 :=
              (congrArg f (Fin.ext (by dsimp; omega))).trans
                (ih (b.1.1 - (s.1.1 - k)) (by omega) (by omega))
            rw [hz, mul_zero]
          · rw [dif_neg hle, mul_zero])
        (fun hn => absurd (Finset.mem_univ _) hn), dif_pos (by omega)] at ht
      exact (congrArg f (Fin.ext (by dsimp; omega))).trans
        ((mul_eq_zero.mp ht).resolve_left hcs)
  rw [eXY.symm_apply_apply] at hinj
  have hfr : Module.finrank K (NakMod K d₁) = Module.finrank K (NakMod K d₂) := by
    simp [NakMod, show d₁ = d₂ by omega]
  let gK : NakMod K d₁ →ₗ[K] NakMod K d₂ := g.restrictScalars K
  have hsurj : Function.Surjective gK :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp
      (show Function.Injective gK from hinj)
  exact hnb ⟨hinj, hsurj⟩

private lemma nakTube_faithful_iff (K : Type u) [Field K] {e h : ℕ} (he : 0 < e) :
    let A := CyclicNakayamaAlgebra K e (h + 1)
    let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ | Sum.inl _ => h + 1 | Sum.inr (_, l) => l.1 + 1
    let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e | Sum.inl i => i | Sum.inr (i, _) => i
    let hd_le : ∀ x, dOf x ≤ h + 1 := fun x => by
      cases x with | inl _ => exact le_rfl | inr p => exact Nat.succ_le_succ (le_of_lt p.2.2)
    let instMA : ∀ x, Module A (NakMod K (dOf x)) :=
      fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
    ∀ {N : ℕ} (idx : Fin N → Fin e ⊕ (Fin e × Fin h)),
      (@FaithfulSMul A (∀ a : Fin N, NakMod K (dOf (idx a)))
        (@Pi.instSMul _ _ _ fun a => (instMA (idx a)).toSMul)) ↔
      (∀ i : Fin e, ∃ a : Fin N, idx a = Sum.inl i) := by
  intro A dOf iOf hd_le instMA N idx
  let _ := instMA
  have hpath_act : ∀ x (k : ℕ) (j : Fin e) (f : Fin (dOf x) → K) (t : Fin (dOf x)),
      (nakPath K e (h + 1) k j • f) t =
        if ht : nakShift he (iOf x) t.1 = j ∧ t.1 + k < dOf x then f ⟨t.1 + k, ht.2⟩
        else 0 := by
    intro x k; induction k with
    | zero =>
      intro j f t
      change nakActHom K he (dOf x) (hd_le x) (iOf x) (nakIdem K e (h + 1) j) f t = _
      simp only [nakActHom, nakIdem, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, add_zero, t.2, and_true]
      split_ifs <;> rfl
    | succ k ih =>
      intro j f t
      change nakActHom K he (dOf x) (hd_le x) (iOf x) _ f t = _
      rw [(nakAlgebra_rels K he).2.2.2.2.2.2.2, map_mul, Module.End.mul_apply]
      simp only [nakActHom, nakArr, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : nakShift he (iOf x) t.1 = j ∧ t.1 + 1 < dOf x
      · rw [dif_pos h1]; change (nakPath K e (h + 1) k _ • f) _ = _; rw [ih]
        have hnxt : nakShift he (iOf x) (t.1 + 1) = nakShift he j 1 := Fin.ext (by
          have hv : ((iOf x).1 + t.1) % e = j.1 := congrArg Fin.val h1.1
          dsimp [nakShift]; rw [← add_assoc, ← Nat.mod_add_mod, hv])
        by_cases hk : t.1 + (k + 1) < dOf x
        · rw [dif_pos ⟨hnxt, by dsimp; omega⟩, dif_pos ⟨h1.1, hk⟩]
          exact congrArg f (Fin.ext (by dsimp; omega))
        · rw [dif_neg (fun h' => hk (by have := h'.2; dsimp at this; omega)),
            dif_neg (fun h' => hk h'.2)]
      · rw [dif_neg h1, dif_neg (fun h' => h1 ⟨h'.1, by omega⟩)]
  refine ⟨fun hf i => ?_, fun hall => ⟨fun {a₁ a₂} ha => ?_⟩⟩
  · by_contra hni
    have hne0 : nakPath K e (h + 1) h i ≠ 0 := fun h0 => by
      let c : Fin e → Fin (h + 1) → K :=
        fun j k => if j = i ∧ k = Fin.last h then 1 else 0
      have hsum0 : (∑ j, ∑ k, c j k • nakPath K e (h + 1) k.1 j) = 0 := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [c, hj]) (by simp),
          Finset.sum_eq_single (Fin.last h) (fun k _ hk => by simp [c, hk]) (by simp)]
        simp [c, Fin.last, h0]
      have hci := congrFun (congrFun
        ((nakAlgebra_span_and_indep K he (Nat.succ_pos h)).2 c hsum0) i) (Fin.last h)
      simp only [c, and_self, ↓reduceIte] at hci; exact one_ne_zero (α := K) hci
    refine hne0 (hf.eq_of_smul_eq_smul fun g => funext fun a => funext fun t => ?_)
    simp only [Pi.smul_apply, zero_smul, Pi.zero_apply]
    rw [hpath_act]; refine dif_neg fun ⟨hsh, hlt⟩ => hni ⟨a, ?_⟩
    obtain ⟨tv, htv⟩ : ∃ tv : ℕ, t.1 = tv := ⟨t.1, rfl⟩
    have htlt : tv + h < dOf (idx a) := htv ▸ hlt
    have htsh : nakShift he (iOf (idx a)) tv = i := htv ▸ hsh
    rcases hx : idx a with j | ⟨j, l⟩
    · rw [hx] at htlt htsh; dsimp [dOf, iOf] at htlt htsh
      have ht0 : tv = 0 := by omega
      rw [ht0, show nakShift he j 0 = j from
        Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt j.2])] at htsh
      exact congrArg Sum.inl htsh
    · rw [hx] at htlt; dsimp [dOf] at htlt; omega
  · rcases (nakAlgebra_span_and_indep K he (Nat.succ_pos h)).1 (a₁ - a₂) with ⟨c, hc⟩
    have hsub : ∀ g : ∀ a : Fin N, NakMod K (dOf (idx a)), (a₁ - a₂) • g = 0 :=
      fun g => by rw [sub_smul, ha, sub_self]
    suffices hc0 : c = 0 by
      rw [hc0] at hc; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hc
      exact sub_eq_zero.mp hc
    funext i₀ k₀
    let t₀ : Fin (h + 1) := ⟨h - k₀.1, by omega⟩
    let i₁ : Fin e := ⟨(i₀.1 + e - t₀.1 % e) % e, Nat.mod_lt _ he⟩
    have hsh1 : nakShift he i₁ t₀.1 = i₀ := Fin.ext (by
      dsimp [nakShift, i₁]; have := Nat.mod_lt t₀.1 he
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
        show i₀.1 + e - t₀.1 % e + t₀.1 % e = i₀.1 + e by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
    rcases hall i₁ with ⟨a, ha1⟩
    let g : ∀ b : Fin N, NakMod K (dOf (idx b)) := fun b t =>
      if t.1 = dOf (idx b) - 1 then 1 else 0
    have h0 := congrFun (congrFun (hsub g) a) ⟨t₀.1, by rw [ha1]; exact t₀.2⟩
    rw [hc] at h0
    simp only [Pi.smul_apply,
      Pi.smul_apply, Pi.zero_apply] at h0
    have heval : ∀ (i : Fin e) (k : Fin (h + 1)),
        (if ht : nakShift he (iOf (idx a)) t₀.1 = i ∧ t₀.1 + k.1 < dOf (idx a) then
          g a ⟨t₀.1 + k.1, ht.2⟩ else 0) = if i = i₀ ∧ k = k₀ then 1 else 0 := by
      intro i k
      have hda : dOf (idx a) = h + 1 := by rw [ha1]
      have hia : nakShift he (iOf (idx a)) t₀.1 = i₀ := by rw [ha1]; exact hsh1
      by_cases hi : i = i₀
      · subst hi; by_cases hk : k = k₀
        · subst hk; rw [dif_pos ⟨hia, by rw [hda]; dsimp [t₀]; omega⟩, if_pos ⟨rfl, rfl⟩]
          dsimp only [g]; rw [if_pos (by rw [hda]; dsimp [t₀]; omega)]
        · have hne := Fin.val_ne_of_ne hk; rw [if_neg fun h' => hk h'.2]
          by_cases hlt : t₀.1 + k.1 < dOf (idx a)
          · rw [dif_pos ⟨hia, hlt⟩]; dsimp only [g]
            rw [if_neg (by rw [hda]; dsimp [t₀]; omega)]
          · rw [dif_neg fun h' => hlt h'.2]
      · rw [if_neg fun h' => hi h'.1, dif_neg fun h' => hi (h'.1.symm.trans hia)]
    have hsum_ev : (∑ i : Fin e, ∑ k : Fin (h + 1), c i k *
        (if ht : nakShift he (iOf (idx a)) t₀.1 = i ∧ t₀.1 + k.1 < dOf (idx a) then
          g a ⟨t₀.1 + k.1, ht.2⟩ else 0)) = c i₀ k₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun k _ => by
          simp [heval, hi]) (by simp),
        Finset.sum_eq_single k₀ (fun k _ hk => by simp [heval, hk]) (by simp)]
      simp [heval]
    have hsum_act : ∀ x : Fin e ⊕ (Fin e × Fin h),
        let _ : Module A (NakMod K (dOf x)) := instMA x
        ∀ (v : NakMod K (dOf x)) (t : Fin (dOf x)),
          ((∑ i : Fin e, ∑ k : Fin (h + 1), c i k • nakPath K e (h + 1) k.1 i) • v) t =
            ∑ i : Fin e, ∑ k : Fin (h + 1), c i k *
              (if ht : nakShift he (iOf x) t.1 = i ∧ t.1 + k.1 < dOf x then
                v ⟨t.1 + k.1, ht.2⟩ else 0) := fun x v t => by
      let _ : Module A (NakMod K (dOf x)) := instMA x
      let _ : IsScalarTower K A (NakMod K (dOf x)) :=
        nakModTower he (dOf x) (by cases x <;> dsimp [dOf] <;> omega) (iOf x)
      simp only [Finset.sum_smul, smul_assoc, Finset.sum_apply, Pi.smul_apply, hpath_act,
        smul_eq_mul]
    exact hsum_ev.symm.trans
      ((hsum_act (idx a) (g a) ⟨t₀.1, by rw [ha1]; exact t₀.2⟩).symm.trans h0)

private lemma nakMkMove_exists (K : Type u) [Field K] {e h : ℕ} (he : 0 < e)
    (dOf : Fin e ⊕ (Fin e × Fin h) → ℕ) (iOf : Fin e ⊕ (Fin e × Fin h) → Fin e)
    (hd_le : ∀ x, dOf x ≤ h + 1) :
    let A := CyclicNakayamaAlgebra K e (h + 1)
    let _ : ∀ x, Module A (NakMod K (dOf x)) :=
      fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
    ∃ mkMove : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ),
        iOf y = nakShift he (iOf x) b → dOf x ≤ dOf y + b →
        NakMod K (dOf x) →ₗ[A] NakMod K (dOf y),
      ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ)
        (hiy : iOf y = nakShift he (iOf x) b) (hdb : dOf x ≤ dOf y + b)
        (f : Fin (dOf x) → K) (t : Fin (dOf y)),
        mkMove x y b hiy hdb f t =
          if ht : t.1 + b < dOf x then f ⟨t.1 + b, ht⟩ else 0 := by
  classical
  let A := CyclicNakayamaAlgebra K e (h + 1)
  let _ : ∀ x, Module A (NakMod K (dOf x)) :=
    fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let mkMove : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ),
      iOf y = nakShift he (iOf x) b → dOf x ≤ dOf y + b →
      NakMod K (dOf x) →ₗ[A] NakMod K (dOf y) := fun x y b hiy hdb =>
    if hlt : b < dOf x then
      nakShiftHom K he (hd_le x) (hd_le y) (dOf x - 1 - b) ⟨by omega, by omega, by
        rw [hiy]; apply Fin.ext; dsimp only [nakShift]
        rw [Nat.mod_add_mod, add_assoc, show b + (dOf x - 1 - b) = dOf x - 1 by omega]⟩
    else 0
  refine ⟨mkMove, fun x y b hiy hdb f t => ?_⟩
  dsimp only [mkMove]
  by_cases hlt : b < dOf x
  · rw [dif_pos hlt]
    change (if h1 : t.1 ≤ dOf x - 1 - b then
      f ⟨dOf x - 1 - (dOf x - 1 - b - t.1), _⟩ else 0) = _
    by_cases ht : t.1 + b < dOf x
    · rw [dif_pos (by omega), dif_pos ht]; congr 1; apply Fin.ext; dsimp only; omega
    · rw [dif_neg (by omega), dif_neg ht]
  · rw [dif_neg hlt, dif_neg (by omega)]; rfl

private lemma nakMesh_exact (K : Type u) [Field K] {e h : ℕ} (he : 0 < e)
    (dOf : Fin e ⊕ (Fin e × Fin h) → ℕ) (iOf : Fin e ⊕ (Fin e × Fin h) → Fin e)
    (hd_eq : dOf = fun | Sum.inl _ => h + 1 | Sum.inr u => u.2.1 + 1)
    (hi_eq : iOf = fun | Sum.inl i => i | Sum.inr u => u.1)
    (hd_le : ∀ x, dOf x ≤ h + 1)
    (mkMove :
      let A := CyclicNakayamaAlgebra K e (h + 1)
      let _ : ∀ x, Module A (NakMod K (dOf x)) :=
        fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
      ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ),
        iOf y = nakShift he (iOf x) b → dOf x ≤ dOf y + b →
        NakMod K (dOf x) →ₗ[A] NakMod K (dOf y))
    (mkMove_apply : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ)
      (hiy : iOf y = nakShift he (iOf x) b) (hdb : dOf x ≤ dOf y + b)
      (f : Fin (dOf x) → K) (t : Fin (dOf y)),
      mkMove x y b hiy hdb f t = if ht : t.1 + b < dOf x then f ⟨t.1 + b, ht⟩ else 0)
    (i : Fin e) (l : Fin h)
    (yR : ∀ hl : l.1 + 1 < h, NakMod K (dOf (Sum.inr (i, ⟨l.1 + 1, hl⟩))))
    (yL : ∀ _ : 0 < l.1, NakMod K (dOf (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
      ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩))))
    (yP : ∀ j : Fin e, (if l.1 + 1 = h then some i else none) = some j →
      NakMod K (dOf (Sum.inl j)))
    (h0 :
      (if hR : l.1 + 1 < h then
        mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr (nakShift he i 1, l)) 1
          (by subst hi_eq; rfl) (by subst hd_eq; dsimp only; omega) (yR hR) else 0) +
      (if hL : 0 < l.1 then
        let w := mkMove (Sum.inr (nakShift he i 1,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩))
          (Sum.inr (nakShift he i 1, l)) 0
          (by subst hi_eq; exact Fin.ext (by
                dsimp only [nakShift]; rw [add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ he)]))
          (by subst hd_eq; dsimp only; omega) (yL hL)
        if !(l.1 + 1 == h) then -w else w else 0) -
      (match hp : (if l.1 + 1 = h then some i else none) with
        | none => 0
        | some j =>
          mkMove (Sum.inl j) (Sum.inr (nakShift he i 1, l)) 1
            (by subst hi_eq; split_ifs at hp; cases Option.some.inj hp; rfl)
            (by subst hd_eq; split_ifs at hp; dsimp only; omega) (yP j hp)) = 0) :
    ∃ x : NakMod K (dOf (Sum.inr (i, l))),
      (∀ hR : l.1 + 1 < h,
        mkMove (Sum.inr (i, l)) (Sum.inr (i, ⟨l.1 + 1, hR⟩)) 0
          (by subst hi_eq; exact Fin.ext (by
                simp only [nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
          (by subst hd_eq; dsimp only; omega) x = yR hR) ∧
      (∀ hL : 0 < l.1,
        mkMove (Sum.inr (i, l))
          (Sum.inr (nakShift he i 1, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)) 1
          (by subst hi_eq; rfl) (by subst hd_eq; dsimp only; omega) x = yL hL) ∧
      (∀ j (hp : (if l.1 + 1 = h then some i else none) = some j),
        mkMove (Sum.inr (i, l)) (Sum.inl j) 0
          (by subst hi_eq; split_ifs at hp; cases Option.some.inj hp
              exact Fin.ext (by simp only [nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
          (by subst hd_eq; dsimp only; omega) x = yP j hp) := by
  classical
  subst hd_eq; subst hi_eq
  let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ
    | Sum.inl _ => h + 1
    | Sum.inr u => u.2.1 + 1
  let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e
    | Sum.inl j => j
    | Sum.inr u => u.1
  by_cases hR : l.1 + 1 < h
  · have hne : l.1 + 1 ≠ h := by omega
    have hmn : (!(l.1 + 1 == h)) = true := by simp [hne]
    have hR_ev : ∀ s : Fin (dOf (Sum.inr (nakShift he i 1, l))),
        yR hR ⟨s.1 + 1, by dsimp [dOf]; omega⟩ =
          if hL : 0 < l.1 then
            (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0)
          else 0 := fun s => by
      have hc := congrFun h0 s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hR, hmn,
        ↓reduceDIte, ↓reduceIte] at hc
      have hs2 : s.1 < l.1 + 1 := s.2
      have h1 : ∀ (v' : Fin e ⊕ (Fin e × Fin h)) p1 p2 (s' : Fin (dOf v')),
          s'.1 = s.1 → mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) v' 1 p1 p2 (yR hR) s' =
          yR hR ⟨s.1 + 1, by dsimp [dOf]; omega⟩ := fun v' p1 p2 s' hs' =>
        (mkMove_apply (Sum.inr (i, ⟨l.1 + 1, hR⟩)) v' 1 p1 p2 (yR hR) s').trans (by
          rw [dif_pos (by have := s.2; dsimp [dOf] at this ⊢; omega)]
          exact congrArg (yR hR) (Fin.ext (by dsimp; omega)))
      by_cases hL : 0 < l.1
      · rw [dif_pos hL, Pi.neg_apply] at hc; rw [dif_pos hL]
        have h2 :=
          mkMove_apply (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
          (Sum.inr (nakShift he i 1, l)) 0
          (Fin.ext (by
            dsimp only [iOf, nakShift]; rw [add_zero]
            exact (Nat.mod_eq_of_lt (nakShift he i 1).2).symm))
          (by change l.1 - 1 + 1 ≤ l.1 + 1 + 0; omega)
          (yL hL) s
        have hc' : yR hR ⟨s.1 + 1, by dsimp [dOf]; omega⟩ -
            (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0) = 0 := by
          have hmn0 : ∀ (fn : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
              NakMod K (dOf (Sum.inr (nakShift he i 1, l)))),
              (match hp : if l.1 + 1 = h then some i else none with
                | none => 0 | some j => fn j hp) = 0 := fun _ => by
            split
            · rfl
            · next _ h0 => exact nomatch (if_neg hne).symm.trans h0
          have hr1 := h1 (Sum.inr (nakShift he i 1, ⟨l.1 + 1 - 1,
            lt_of_le_of_lt (Nat.sub_le _ 1) hR⟩))
            (by dsimp [iOf]) (by dsimp [dOf]; omega)
            ⟨s.1, by change s.1 < l.1 + 1 - 1 + 1; omega⟩ rfl
          have hl1 : (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0) =
              mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
                (Sum.inr (nakShift he i 1, l)) 0
                (Fin.ext (by dsimp only [iOf, nakShift]; rw [add_zero]
                             exact (Nat.mod_eq_of_lt (nakShift he i 1).2).symm))
                (by change l.1 - 1 + 1 ≤ l.1 + 1 + 0; omega) (yL hL) s := by
            refine Eq.trans ?_ h2.symm
            by_cases hs : s.1 < l.1
            · rw [dif_pos hs, dif_pos (by dsimp only [dOf]; omega)]
              exact congrArg (yL hL) (Fin.ext (add_zero s.1).symm)
            · rw [dif_neg hs, dif_neg (by dsimp only [dOf]; omega)]
          rw [sub_eq_add_neg, ← hr1, hl1]; refine Eq.trans ?_ hc
          rw [hmn0, Pi.zero_apply, sub_zero]; rfl
        exact sub_eq_zero.mp hc'
      · rw [dif_neg hL, Pi.zero_apply, add_zero] at hc; rw [dif_neg hL]
        have hmn0 : ∀ (fn : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
            NakMod K (dOf (Sum.inr (nakShift he i 1, l)))),
            (match hp : if l.1 + 1 = h then some i else none with
              | none => 0 | some j => fn j hp) = 0 := fun _ => by
          split
          · rfl
          · next _ h0 => exact nomatch (if_neg hne).symm.trans h0
        rw [hmn0, Pi.zero_apply, sub_zero] at hc
        exact (h1 (Sum.inr (nakShift he i 1,
            ⟨l.1 + 1 - 1, lt_of_le_of_lt (Nat.sub_le _ 1) hR⟩))
          (by dsimp [iOf]) (by dsimp [dOf]; omega)
          ⟨s.1, by change s.1 < l.1 + 1 - 1 + 1; omega⟩ rfl).symm.trans hc
    refine ⟨fun t => yR hR ⟨t.1, by have := t.2; dsimp [dOf] at this ⊢; omega⟩,
      fun hR' => funext fun t => (mkMove_apply (Sum.inr (i, l))
        (Sum.inr (i, ⟨l.1 + 1, hR'⟩)) 0
        (Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2]))
        (by dsimp [dOf]; omega)
        (fun t => yR hR ⟨t.1, by have := t.2; dsimp [dOf] at this ⊢; omega⟩) t).trans (by
        by_cases ht : t.1 < l.1 + 1
        · rw [dif_pos (by dsimp [dOf]; omega)]; rfl
        · have htl : t.1 = l.1 + 1 := by have := t.2; dsimp [dOf] at this; omega
          rw [dif_neg (by dsimp [dOf]; omega)]
          have hz := hR_ev ⟨l.1, by dsimp [dOf]; omega⟩
          have hz0 : yR hR ⟨l.1 + 1, by dsimp [dOf]; omega⟩ = 0 := by
            by_cases hL : 0 < l.1
            · rwa [dif_pos hL, dif_neg (Nat.lt_irrefl _)] at hz
            · rwa [dif_neg hL] at hz
          exact hz0.symm.trans (congrArg (yR hR') (Fin.ext htl.symm))),
      fun hL => funext fun t => (mkMove_apply (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
        1 (by dsimp [iOf]) (by change l.1 + 1 ≤ l.1 - 1 + 1 + 1; omega) _ t).trans (by
        have ht2 : t.1 < l.1 := by have := t.2; dsimp [dOf] at this; omega
        rw [dif_pos (by change t.1 + 1 < l.1 + 1; omega)]
        have hz := hR_ev ⟨t.1, show t.1 < l.1 + 1 by omega⟩
        rw [dif_pos hL, dif_pos ht2] at hz; exact hz),
      fun _ hp => by simp [hne] at hp⟩
  · have heq : l.1 + 1 = h := by have := l.2; omega
    have hmn : (!(l.1 + 1 == h)) = false := by simp [heq]
    have hp0 : (if l.1 + 1 = h then some i else none) = some i := if_pos heq
    have hP_ev : ∀ s : Fin (dOf (Sum.inr (nakShift he i 1, l))),
        yP i hp0 ⟨s.1 + 1, by dsimp [dOf]; omega⟩ =
          if hL : 0 < l.1 then
            (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0)
          else 0 := fun s => by
      have hc := congrFun h0 s
      simp only [Pi.sub_apply, Pi.zero_apply, hR, hmn, Bool.false_eq_true,
        ↓reduceDIte, zero_add] at hc
      have hmp : (match hp : (if l.1 + 1 = h then some i else none) with
          | none => (0 : NakMod K (dOf (Sum.inr (nakShift he i 1, l))))
          | some j => mkMove (Sum.inl j) (Sum.inr (nakShift he i 1, l)) 1
              (by have : i = j := Option.some.inj (hp0.symm.trans hp); subst this; rfl)
              (by dsimp [dOf]; omega) (yP j hp)) =
          mkMove (Sum.inl i) (Sum.inr (nakShift he i 1, l)) 1 rfl
            (by dsimp [dOf]; omega) (yP i hp0) :=
        (by
        split
        · next hp_ => cases (hp0).symm.trans hp_
        · next _ hp_ => cases Option.some.inj ((hp0).symm.trans hp_); rfl)
      have hmp_s := congrFun hmp s
      have hc0 : (if hL : 0 < l.1 then
            mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
              (Sum.inr (nakShift he i 1, l)) 0
              (Fin.ext (by dsimp [iOf, nakShift]; rw [Nat.mod_mod]))
              (by dsimp [dOf]; omega) (yL hL)
          else 0) s -
          mkMove (Sum.inl i) (Sum.inr (nakShift he i 1, l)) 1 rfl
            (by dsimp [dOf]; omega) (yP i hp0) s = 0 := by
        rw [← hmp_s]; exact hc
      clear hc; have hc := hc0
      have hs2 : s.1 < l.1 + 1 := s.2
      have h1 : ∀ p1 p2, mkMove (Sum.inl i) (Sum.inr (nakShift he i 1, l))
          1 p1 p2 (yP i hp0) s = yP i hp0 ⟨s.1 + 1, by dsimp [dOf]; omega⟩ := fun p1 p2 =>
        (mkMove_apply (Sum.inl i) (Sum.inr (nakShift he i 1, l)) 1 p1 p2 (yP i hp0) s).trans
          (dif_pos (by have := s.2; dsimp [dOf] at this ⊢; omega))
      by_cases hL : 0 < l.1
      · simp only [hL, ↓reduceDIte] at hc ⊢
        have h2 :=
          mkMove_apply (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
          (Sum.inr (nakShift he i 1, l)) 0
          (Fin.ext (by
            dsimp only [iOf, nakShift]; rw [add_zero]
            exact (Nat.mod_eq_of_lt (nakShift he i 1).2).symm))
          (by change l.1 - 1 + 1 ≤ l.1 + 1 + 0; omega)
          (yL hL) s
        have hc' : (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0) -
            yP i hp0 ⟨s.1 + 1, by dsimp [dOf]; omega⟩ = 0 := by
          have hl1 : (if hs : s.1 < l.1 then yL hL ⟨s.1, by dsimp [dOf]; omega⟩ else 0) =
              mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
                (Sum.inr (nakShift he i 1, l)) 0
                (Fin.ext (by dsimp only [iOf, nakShift]; rw [add_zero]
                             exact (Nat.mod_eq_of_lt (nakShift he i 1).2).symm))
                (by change l.1 - 1 + 1 ≤ l.1 + 1 + 0; omega) (yL hL) s := by
            refine Eq.trans ?_ h2.symm
            by_cases hs : s.1 < l.1
            · rw [dif_pos hs, dif_pos (by dsimp only [dOf]; omega)]
              exact congrArg (yL hL) (Fin.ext (add_zero s.1).symm)
            · rw [dif_neg hs, dif_neg (by dsimp only [dOf]; omega)]
          have hp1 : mkMove (Sum.inl i) (Sum.inr (nakShift he i 1, l)) 1
              (by dsimp [iOf]) (by dsimp [dOf]; omega) (yP i hp0) s =
              yP i hp0 ⟨s.1 + 1, by dsimp [dOf]; omega⟩ :=
            h1 (by dsimp [iOf]) (by dsimp [dOf]; omega)
          rw [hl1, ← hp1]; exact hc
        exact (sub_eq_zero.mp hc').symm
      · simp only [hL, ↓reduceDIte, Pi.zero_apply, zero_sub, neg_eq_zero] at hc
        rw [dif_neg hL]
        exact (h1 (by dsimp [iOf]) (by dsimp [dOf]; omega)).symm.trans hc
    refine ⟨fun t => yP i hp0 ⟨t.1, by have := t.2; dsimp [dOf] at this ⊢; omega⟩,
      fun hR' => absurd hR' hR,
      fun hL => funext fun t => (mkMove_apply (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
        1 (by dsimp [iOf]) (by change l.1 + 1 ≤ l.1 - 1 + 1 + 1; omega) _ t).trans (by
        have ht2 : t.1 < l.1 := by have := t.2; dsimp [dOf] at this; omega
        rw [dif_pos (by change t.1 + 1 < l.1 + 1; omega)]
        have hz := hP_ev ⟨t.1, by dsimp [dOf]; omega⟩
        rw [dif_pos hL, dif_pos ht2] at hz; exact hz),
      fun j hp => by
        have hji : j = i := (by simpa [heq] using hp : i = j).symm
        cases hji; dsimp only
        exact funext fun t => (mkMove_apply (Sum.inr (i, l))
          (Sum.inl i) 0 (Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2]))
          (by dsimp [dOf]; omega) _ t).trans (by
          by_cases ht : t.1 < l.1 + 1
          · rw [dif_pos (by dsimp [dOf]; omega)]
            exact congrArg (fun p => yP i p ⟨t.1, _⟩) (Subsingleton.elim hp0 hp)
          · have htl : t.1 = l.1 + 1 := by have := t.2; omega
            rw [dif_neg (by dsimp [dOf]; omega)]
            have hz := hP_ev ⟨l.1, by dsimp [dOf]; omega⟩
            have hz0 : yP i hp0 ⟨l.1 + 1, by dsimp [dOf]; omega⟩ = 0 := by
              by_cases hL : 0 < l.1
              · rwa [dif_pos hL, dif_neg (Nat.lt_irrefl _)] at hz
              · rwa [dif_neg hL] at hz
            have hpe : yP i hp0 = yP i hp := congrArg (yP i) (Subsingleton.elim _ _)
            rw [hpe] at hz0
            exact hz0.symm.trans (congrArg (yP i hp) (Fin.ext htl.symm)))⟩

private lemma nakMesh_left (K : Type u) [Field K] {e h : ℕ} (he : 0 < e)
    (dOf : Fin e ⊕ (Fin e × Fin h) → ℕ) (iOf : Fin e ⊕ (Fin e × Fin h) → Fin e)
    (hd_eq : dOf = fun | Sum.inl _ => h + 1 | Sum.inr u => u.2.1 + 1)
    (hi_eq : iOf = fun | Sum.inl i => i | Sum.inr u => u.1)
    (hd_le : ∀ x, dOf x ≤ h + 1)
    (mkMove :
      let A := CyclicNakayamaAlgebra K e (h + 1)
      let _ : ∀ x, Module A (NakMod K (dOf x)) :=
        fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
      ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ),
        iOf y = nakShift he (iOf x) b → dOf x ≤ dOf y + b →
        NakMod K (dOf x) →ₗ[A] NakMod K (dOf y))
    (mkMove_apply : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ)
      (hiy : iOf y = nakShift he (iOf x) b) (hdb : dOf x ≤ dOf y + b)
      (f : Fin (dOf x) → K) (t : Fin (dOf y)),
      mkMove x y b hiy hdb f t = if ht : t.1 + b < dOf x then f ⟨t.1 + b, ht⟩ else 0)
    (i : Fin e) (l : Fin h) (y : Fin e ⊕ (Fin e × Fin h)) :
    let A := CyclicNakayamaAlgebra K e (h + 1)
    let instMA : ∀ x, Module A (NakMod K (dOf x)) :=
      fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
    let _ := instMA
    ∀ (g : NakMod K (dOf (Sum.inr (i, l))) →ₗ[A] NakMod K (dOf y)),
      ¬ Function.Bijective g →
      ∃ (αR : ∀ hR : l.1 + 1 < h,
          NakMod K (dOf (Sum.inr (i, ⟨l.1 + 1, hR⟩))) →ₗ[A] NakMod K (dOf y))
        (αL : ∀ _ : 0 < l.1,
          NakMod K (dOf (Sum.inr (nakShift he i 1,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩))) →ₗ[A] NakMod K (dOf y))
        (αP : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
          NakMod K (dOf (Sum.inl j)) →ₗ[A] NakMod K (dOf y)),
        ∀ x,
          (if hR : l.1 + 1 < h then αR hR (mkMove (Sum.inr (i, l))
            (Sum.inr (i, ⟨l.1 + 1, hR⟩)) 0
            (by subst hi_eq; exact Fin.ext (by
                  simp only [nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
            (by subst hd_eq; dsimp only; omega) x) else 0) +
          (if hL : 0 < l.1 then αL hL (mkMove (Sum.inr (i, l))
            (Sum.inr (nakShift he i 1, ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩)) 1
            (by subst hi_eq; rfl) (by subst hd_eq; dsimp only; omega) x) else 0) +
          (match hp : (if l.1 + 1 = h then some i else none) with
            | none => 0
            | some j => αP j hp (mkMove (Sum.inr (i, l)) (Sum.inl j) 0
                (by subst hi_eq; split_ifs at hp; cases Option.some.inj hp
                    exact Fin.ext (by simp only [nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
                (by subst hd_eq; dsimp only; omega) x)) = g x := by
  classical
  subst hd_eq; subst hi_eq
  intro A instMA _ g hnb
  let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ
    | Sum.inl _ => h + 1
    | Sum.inr u => u.2.1 + 1
  let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e
    | Sum.inl j => j
    | Sum.inr u => u.1
  have hd_pos : ∀ z, 0 < dOf z := by rintro (_ | _) <;> exact Nat.succ_pos _
  let instMK : ∀ z, Module K (NakMod K (dOf z)) := fun _ => Pi.module _ _ _
  let instTw : ∀ z, @IsScalarTower K A (NakMod K (dOf z)) _ (instMA z).toSMul (instMK z).toSMul :=
    fun z => nakModTower he (dOf z) (hd_le z) (iOf z)
  have htop_kill : ∀ (a b : Fin e ⊕ (Fin e × Fin h)),
      let _ := instMA a; let _ := instMA b
      ∀ (φ : NakMod K (dOf a) →ₗ[A] NakMod K (dOf b)), ¬ Function.Bijective φ →
      ∀ s, s.1.1 + 1 = dOf a → s.1.1 + 1 = dOf b →
        nakHomEquiv K he (hd_pos a) (hd_le a) (hd_le b) (iOf a) (iOf b) φ s = 0 :=
    fun a b => nakHom_top_eq_zero K he (hd_pos a) (hd_le a) (hd_le b) (iOf a) (iOf b)
  let _ : Module A (NakMod K (dOf (Sum.inr (i, l)))) := instMA (Sum.inr (i, l))
  let _ : Module A (NakMod K (dOf y)) := instMA y
  let _ : IsScalarTower K A (NakMod K (dOf (Sum.inr (i, l)))) :=
    instTw (Sum.inr (i, l))
  let _ : IsScalarTower K A (NakMod K (dOf y)) := instTw y
  have hl1 : l.1 - 1 < h := by have := l.2; omega
  let _ : Module A (NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)))) :=
    instMA (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))
  let _ : IsScalarTower K A
      (NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)))) :=
    instTw (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))
  let _ : ∀ (hR : l.1 + 1 < h),
      Module A (NakMod K (dOf (Sum.inr (i, ⟨l.1 + 1, hR⟩)))) :=
    fun hR => instMA (Sum.inr (i, ⟨l.1 + 1, hR⟩))
  let _ : ∀ j : Fin e, Module A (NakMod K (dOf (Sum.inl j))) :=
    fun j => instMA (Sum.inl j)
  let eX := nakHomEquiv K he (hd_pos (Sum.inr (i, l))) (hd_le (Sum.inr (i, l)))
    (hd_le y) i (iOf y)
  let c := eX g
  -- Split `g = ∑_s c_s • shift_s` into `s = l` (factors via `fR` or `fP` since `l + 1 < d_y`)
  -- and `s < l` (factors via `fL`, valid since `0 < l`).
  have htop : ∀ s : {s : Fin (dOf y) // nakValidShift he (l.1 + 1) (dOf y) i (iOf y) s.1},
      s.1.1 = l.1 → c s = 0 ∨ l.1 + 1 < dOf y := fun s hsl => by
    by_cases hlt : l.1 + 1 < dOf y
    · exact Or.inr hlt
    · exact Or.inl (htop_kill (Sum.inr (i, l)) y g hnb s (by dsimp [dOf]; omega)
        (by have := s.1.2; omega))
  let mkUp' : ∀ (z : Fin e ⊕ (Fin e × Fin h)), dOf z = l.1 + 2 → iOf z = i →
      NakMod K (dOf z) →ₗ[A] NakMod K (dOf y) := fun z hdz hiz =>
    ∑ s : {s : Fin (dOf y) // nakValidShift he (l.1 + 1) (dOf y) i (iOf y) s.1},
      if h1 : s.1.1 = l.1 ∧ l.1 + 1 < dOf y then
        c s • nakShiftHom K he (hd_le z) (hd_le y) (l.1 + 1)
          ⟨by change l.1 + 1 < dOf z; rw [hdz]; omega, h1.2, Fin.ext (by
            change _ = (nakShift he (iOf z) (dOf z - 1)).1
            rw [hdz, hiz, show l.1 + 2 - 1 = l.1 + 1 by omega]
            have h2 := congrArg Fin.val s.2.2.2; dsimp [nakShift] at h2 ⊢
            rw [h1.1] at h2
            rw [show (iOf y).1 + (l.1 + 1) = ((iOf y).1 + l.1) + 1 by omega,
              ← Nat.mod_add_mod, h2, Nat.mod_add_mod, add_assoc])⟩
      else 0
  let αL : ∀ _ : 0 < l.1,
      NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))) →ₗ[A]
        NakMod K (dOf y) := fun hL =>
    ∑ s : {s : Fin (dOf y) // nakValidShift he (l.1 + 1) (dOf y) i (iOf y) s.1},
      if h1 : s.1.1 < l.1 then
        c s • nakShiftHom K he
          (hd_le (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))) (hd_le y) s.1.1
          ⟨by dsimp [dOf]; omega, s.1.2, Fin.ext (by
            have h2 := congrArg Fin.val s.2.2.2; dsimp [nakShift, dOf] at h2 ⊢
            rwa [Nat.mod_add_mod, add_assoc, show 1 + (l.1 - 1) = l.1 by omega])⟩
      else 0
  have hevUp : ∀ (z : Fin e ⊕ (Fin e × Fin h)) (hdz : dOf z = l.1 + 2) (hiz : iOf z = i)
      p1 p2 (x : NakMod K (dOf (Sum.inr (i, l)))) (t : Fin (dOf y)),
      mkUp' z hdz hiz (mkMove (Sum.inr (i, l)) z 0 p1 p2 x) t =
        ∑ s, if s.1.1 = l.1 then c s * nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y)
          s.1.1 s.2 x t else 0 := fun z hdz hiz p1 p2 x t => by
    simp only [mkUp', LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsl : s.1.1 = l.1
    · rw [if_pos hsl]; rcases htop s hsl with hcs | hlt
      · split_ifs <;> simp [hcs]
      · rw [dif_pos ⟨hsl, hlt⟩]; simp only [LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, nakShiftHom, LinearMap.coe_mk, AddHom.coe_mk, mkMove_apply,
          add_zero, dOf]
        congr 1; by_cases ht : t.1 ≤ l.1
        · have hdz' : dOf z - 1 - (l.1 + 1 - t.1) < l.1 + 1 := by omega
          rw [dif_pos (by omega), dif_pos hdz', dif_pos (by omega)]
          exact congrArg x (Fin.ext (show dOf z - 1 - (l.1 + 1 - t.1) =
            l.1 + 1 - 1 - (s.1.1 - t.1) by omega))
        · have hgt : ¬ t.1 ≤ s.1.1 := by omega
          rw [dif_neg hgt]
          by_cases ht1 : t.1 ≤ l.1 + 1
          · have hng : ¬ dOf z - 1 - (l.1 + 1 - t.1) < l.1 + 1 := by omega
            rw [dif_pos ht1, dif_neg hng]
          · rw [dif_neg ht1]
    · rw [if_neg hsl, dif_neg fun h => hsl h.1]; rfl
  have hevL : ∀ (hL : 0 < l.1) p1 p2 (x : NakMod K (dOf (Sum.inr (i, l)))) (t : Fin (dOf y)),
      αL hL (mkMove (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)) 1 p1 p2 x) t =
        ∑ s, if s.1.1 < l.1 then c s * nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y)
          s.1.1 s.2 x t else 0 := fun hL p1 p2 x t => by
    simp only [αL, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hlt : s.1.1 < l.1
    · rw [if_pos hlt, dif_pos hlt]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, nakShiftHom,
        LinearMap.coe_mk, AddHom.coe_mk, mkMove_apply, dOf]
      congr 1; by_cases ht : t.1 ≤ s.1.1
      · rw [dif_pos ht, dif_pos ht, dif_pos (by omega)]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · rw [dif_neg ht, dif_neg ht]
    · rw [if_neg hlt, dif_neg hlt]; rfl
  refine ⟨fun hR => mkUp' (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl, αL,
    fun j hp => mkUp' (Sum.inl j)
      (by have : l.1 + 1 = h := by by_contra hn; simp [hn] at hp
          dsimp [dOf]; omega)
      (by split_ifs at hp; exact (Option.some.inj hp).symm), fun x => ?_⟩
  have hgx : g = eX.symm c := (eX.symm_apply_apply g).symm
  ext t
  have hsum_all : (∑ s, if s.1.1 = l.1 then c s *
        nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t else 0) +
      (∑ s, if s.1.1 < l.1 then c s *
        nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t else 0) =
      g x t := by
    rw [hgx, ← Finset.sum_add_distrib]
    have hrhs : eX.symm c x t = ∑ s,
        c s * nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t := by
      dsimp only [eX, nakHomEquiv, LinearEquiv.coe_symm_mk]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hrhs]; refine Finset.sum_congr rfl fun s _ => ?_
    have hle : s.1.1 ≤ l.1 := by have := s.2.1; dsimp [dOf] at this; omega
    rcases eq_or_lt_of_le hle with h1 | h1
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos h1, zero_add]
  rw [← hsum_all]; dsimp only
  have hL_ev : ∀ (hL : 0 < l.1) p1 p2,
      αL hL (mkMove (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)) 1 p1 p2 x) t =
        ∑ s, if s.1.1 < l.1 then c s *
          nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t else 0 :=
    fun hL p1 p2 => hevL hL p1 p2 x t
  by_cases hR : l.1 + 1 < h
  · have hne : l.1 + 1 ≠ h := by omega
    have hL_p : (if hL : 0 < l.1 then αL hL (mkMove (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)) 1 rfl
        (by dsimp [dOf]; omega) x) else 0) t =
        ∑ s, if s.1.1 < l.1 then c s *
          nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t else 0 := by
      by_cases hL2 : 0 < l.1; · rw [dif_pos hL2]; exact hL_ev hL2 rfl (by dsimp [dOf]; omega)
      · rw [dif_neg hL2]; symm; exact Finset.sum_eq_zero fun s _ => if_neg (by omega)
    simp only [hR, ↓reduceDIte]
    have hmn0 : ∀ (fn : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
        NakMod K (dOf y)),
        (match hp : if l.1 + 1 = h then some i else none with
          | none => (0 : NakMod K (dOf y)) | some j => fn j hp) = 0 := fun _ => by
      split
      · rfl
      · next _ hp_ => exact nomatch (if_neg hne).symm.trans hp_
    rw [hmn0, add_zero]
    exact congrArg₂ (· + ·) (hevUp (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl
      (Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2]))
      (by dsimp [dOf]; omega) x t) hL_p
  · have heq : l.1 + 1 = h := by have := l.2; omega
    have hL_p : (if hL : 0 < l.1 then αL hL (mkMove (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)) 1 rfl
        (by dsimp [dOf]; omega) x) else 0) t =
        ∑ s, if s.1.1 < l.1 then c s *
          nakShiftHom K he (hd_le (Sum.inr (i, l))) (hd_le y) s.1.1 s.2 x t else 0 := by
      by_cases hL2 : 0 < l.1; · rw [dif_pos hL2]; exact hL_ev hL2 rfl (by dsimp [dOf]; omega)
      · rw [dif_neg hL2]; symm; exact Finset.sum_eq_zero fun s _ => if_neg (by omega)
    simp only [hR, ↓reduceDIte, zero_add]
    have hms0 : ∀ (fn : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
        NakMod K (dOf y)),
        (match hp : if l.1 + 1 = h then some i else none with
          | none => (0 : NakMod K (dOf y)) | some j => fn j hp) = fn i (if_pos heq) :=
      fun _ => by
        split
        · next hp_ => exact nomatch (if_pos heq).symm.trans hp_
        · next _ hp_ => cases Option.some.inj ((if_pos heq).symm.trans hp_); rfl
    rw [hms0]
    exact (congrArg₂ (· + ·) hL_p
      (hevUp (Sum.inl i) (by dsimp [dOf]; omega) rfl
        (Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2]))
        (by dsimp [dOf]; omega) x t)).trans (add_comm _ _)

private lemma nakMesh_right (K : Type u) [Field K] {e h : ℕ} (he : 0 < e)
    (dOf : Fin e ⊕ (Fin e × Fin h) → ℕ) (iOf : Fin e ⊕ (Fin e × Fin h) → Fin e)
    (hd_eq : dOf = fun | Sum.inl _ => h + 1 | Sum.inr u => u.2.1 + 1)
    (hi_eq : iOf = fun | Sum.inl i => i | Sum.inr u => u.1)
    (hd_le : ∀ x, dOf x ≤ h + 1)
    (mkMove :
      let A := CyclicNakayamaAlgebra K e (h + 1)
      let _ : ∀ x, Module A (NakMod K (dOf x)) :=
        fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
      ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ),
        iOf y = nakShift he (iOf x) b → dOf x ≤ dOf y + b →
        NakMod K (dOf x) →ₗ[A] NakMod K (dOf y))
    (mkMove_apply : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (b : ℕ)
      (hiy : iOf y = nakShift he (iOf x) b) (hdb : dOf x ≤ dOf y + b)
      (f : Fin (dOf x) → K) (t : Fin (dOf y)),
      mkMove x y b hiy hdb f t = if ht : t.1 + b < dOf x then f ⟨t.1 + b, ht⟩ else 0)
    (i : Fin e) (l : Fin h) (x : Fin e ⊕ (Fin e × Fin h)) :
    let A := CyclicNakayamaAlgebra K e (h + 1)
    let instMA : ∀ z, Module A (NakMod K (dOf z)) :=
      fun z => nakModInst he (dOf z) (hd_le z) (iOf z)
    let _ := instMA
    ∀ (g : NakMod K (dOf x) →ₗ[A] NakMod K (dOf (Sum.inr (nakShift he i 1, l)))),
      ¬ Function.Bijective g →
      ∃ (βR : ∀ hR : l.1 + 1 < h,
          NakMod K (dOf x) →ₗ[A] NakMod K (dOf (Sum.inr (i, ⟨l.1 + 1, hR⟩))))
        (βL : ∀ _ : 0 < l.1,
          NakMod K (dOf x) →ₗ[A] NakMod K (dOf (Sum.inr (nakShift he i 1,
            ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩))))
        (βP : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
          NakMod K (dOf x) →ₗ[A] NakMod K (dOf (Sum.inl j))),
        ∀ z,
          (if hR : l.1 + 1 < h then
            mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr (nakShift he i 1, l)) 1
              (by subst hi_eq; rfl) (by subst hd_eq; dsimp only; omega) (βR hR z) else 0) +
          (if hL : 0 < l.1 then
            let w := mkMove (Sum.inr (nakShift he i 1,
                ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le l.1 1) l.2⟩))
              (Sum.inr (nakShift he i 1, l)) 0
              (by subst hi_eq; exact Fin.ext (by
                    dsimp only [nakShift]; rw [add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ he)]))
              (by subst hd_eq; dsimp only; omega) (βL hL z)
            if !(l.1 + 1 == h) then -w else w else 0) -
          (match hp : (if l.1 + 1 = h then some i else none) with
            | none => 0
            | some j => mkMove (Sum.inl j) (Sum.inr (nakShift he i 1, l)) 1
                (by subst hi_eq; split_ifs at hp; cases Option.some.inj hp; rfl)
                (by subst hd_eq; split_ifs at hp; dsimp only; omega) (βP j hp z)) = g z := by
  classical
  subst hd_eq; subst hi_eq
  intro A instMA _ g hnb
  let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ
    | Sum.inl _ => h + 1
    | Sum.inr u => u.2.1 + 1
  let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e
    | Sum.inl j => j
    | Sum.inr u => u.1
  have hd_pos : ∀ z, 0 < dOf z := by rintro (_ | _) <;> exact Nat.succ_pos _
  let instMK : ∀ z, Module K (NakMod K (dOf z)) := fun _ => Pi.module _ _ _
  let instTw : ∀ z, @IsScalarTower K A (NakMod K (dOf z)) _ (instMA z).toSMul (instMK z).toSMul :=
    fun z => nakModTower he (dOf z) (hd_le z) (iOf z)
  have htop_kill : ∀ (a b : Fin e ⊕ (Fin e × Fin h)),
      let _ := instMA a; let _ := instMA b
      ∀ (φ : NakMod K (dOf a) →ₗ[A] NakMod K (dOf b)), ¬ Function.Bijective φ →
      ∀ s, s.1.1 + 1 = dOf a → s.1.1 + 1 = dOf b →
        nakHomEquiv K he (hd_pos a) (hd_le a) (hd_le b) (iOf a) (iOf b) φ s = 0 :=
    fun a b => nakHom_top_eq_zero K he (hd_pos a) (hd_le a) (hd_le b) (iOf a) (iOf b)
  let _ : Module A (NakMod K (dOf x)) := instMA x
  let _ : Module A (NakMod K (dOf (Sum.inr (nakShift he i 1, l)))) :=
    instMA (Sum.inr (nakShift he i 1, l))
  let _ : IsScalarTower K A (NakMod K (dOf x)) := instTw x
  let _ : IsScalarTower K A (NakMod K (dOf (Sum.inr (nakShift he i 1, l)))) :=
    instTw (Sum.inr (nakShift he i 1, l))
  have hl1 : l.1 - 1 < h := by have := l.2; omega
  let _ : Module A (NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)))) :=
    instMA (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))
  let _ : IsScalarTower K A
      (NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)))) :=
    instTw (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))
  let _ : ∀ (hR : l.1 + 1 < h),
      Module A (NakMod K (dOf (Sum.inr (i, ⟨l.1 + 1, hR⟩)))) :=
    fun hR => instMA (Sum.inr (i, ⟨l.1 + 1, hR⟩))
  let _ : ∀ j : Fin e, Module A (NakMod K (dOf (Sum.inl j))) :=
    fun j => instMA (Sum.inl j)
  let v : Fin e × Fin h := (nakShift he i 1, l)
  let eV := nakHomEquiv K he (hd_pos x) (hd_le x) (hd_le (Sum.inr v)) (iOf x)
    (nakShift he i 1)
  let c := eV g
  have htop : ∀ s : {s : Fin (l.1 + 1) // nakValidShift he (dOf x) (l.1 + 1) (iOf x)
      (nakShift he i 1) s.1}, s.1.1 = l.1 → c s = 0 ∨ l.1 + 1 < dOf x := fun s hsl => by
    by_cases hlt : l.1 + 1 < dOf x
    · exact Or.inr hlt
    · exact Or.inl (htop_kill x (Sum.inr (nakShift he i 1, l)) g hnb s
        (by have := s.2.1; omega) (by dsimp [dOf]; omega))
  let mkUpR : ∀ (z : Fin e ⊕ (Fin e × Fin h)), dOf z = l.1 + 2 → iOf z = i →
      NakMod K (dOf x) →ₗ[A] NakMod K (dOf z) := fun z hdz hiz =>
    ∑ s : {s : Fin (l.1 + 1) // nakValidShift he (dOf x) (l.1 + 1) (iOf x)
        (nakShift he i 1) s.1},
      if h1 : s.1.1 = l.1 ∧ l.1 + 1 < dOf x then
        c s • nakShiftHom K he (hd_le x) (hd_le z) (l.1 + 1)
          ⟨h1.2, by change l.1 + 1 < dOf z; rw [hdz]; omega, Fin.ext (by
            change (nakShift he (iOf z) (l.1 + 1)).1 = _
            rw [hiz]; have h2 := congrArg Fin.val s.2.2.2
            dsimp [nakShift] at h2 ⊢; rw [h1.1] at h2
            simpa [Nat.mod_add_mod, add_assoc, add_comm 1 l.1] using h2)⟩
      else 0
  let βL : ∀ hL : 0 < l.1, NakMod K (dOf x) →ₗ[A]
      NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))) :=
    fun hL =>
      let sgnC : K := if !(l.1 + 1 == h) then -1 else 1
      ∑ s : {s : Fin (l.1 + 1) // nakValidShift he (dOf x) (l.1 + 1) (iOf x)
          (nakShift he i 1) s.1},
        if h1 : s.1.1 < l.1 then
          (sgnC * c s) • nakShiftHom K he (hd_le x)
            (hd_le (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))) s.1.1
            ⟨s.2.1, by dsimp [dOf]; omega, s.2.2.2⟩
        else 0
  refine ⟨fun hR => mkUpR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl, βL,
    fun j hp => -mkUpR (Sum.inl j)
      (by have : l.1 + 1 = h := by by_contra hn; simp [hn] at hp
          dsimp [dOf]; omega)
      (by split_ifs at hp; exact (Option.some.inj hp).symm), fun z => ?_⟩
  rw [show g = eV.symm c from (eV.symm_apply_apply g).symm]
  ext t
  have hevalR : ∀ (w : Fin e ⊕ (Fin e × Fin h)) (hdw : dOf w = l.1 + 2) (hiw : iOf w = i)
      (p1 p2), mkMove w (Sum.inr v) 1 p1 p2 (mkUpR w hdw hiw z) t =
      ∑ s : {s : Fin (l.1 + 1) // nakValidShift he (dOf x) (l.1 + 1) (iOf x)
          (nakShift he i 1) s.1},
        if s.1.1 = l.1 then c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v))
          s.1.1 s.2 z t else 0 := fun w hdw hiw p1 p2 => by
    refine (mkMove_apply w (Sum.inr v) 1 p1 p2 _ t).trans ?_
    have ht2 : t.1 < l.1 + 1 := t.2
    rw [dif_pos (by change t.1 + 1 < dOf w; rw [hdw]; omega)]
    simp only [mkUpR, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsl : s.1.1 = l.1
    · rw [if_pos hsl]; rcases htop s hsl with hcs | hlt
      · split_ifs <;> simp [hcs]
      · rw [dif_pos ⟨hsl, hlt⟩]; dsimp only [LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul]; congr 1
        change (if h1 : t.1 + 1 ≤ l.1 + 1 then z ⟨dOf x - 1 - (l.1 + 1 - (t.1 + 1)), _⟩
          else 0) = if h2 : t.1 ≤ s.1.1 then z ⟨dOf x - 1 - (s.1.1 - t.1), _⟩ else 0
        have ht : t.1 ≤ l.1 := by omega
        rw [dif_pos (by omega), dif_pos (by omega)]; congr 1; apply Fin.ext; dsimp; omega
    · rw [if_neg hsl, dif_neg fun h => hsl h.1]; rfl
  have hp_d : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
      dOf (Sum.inl j) = l.1 + 2 := fun j hp => by
    have : l.1 + 1 = h := by by_contra hn; simp [hn] at hp
    dsimp [dOf]; omega
  have hp_i : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
      iOf (Sum.inl j) = i := fun j hp => by
    split_ifs at hp; exact (Option.some.inj hp).symm
  have hp_mv : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
      dOf (Sum.inl j) ≤ dOf (Sum.inr v) + 1 := fun j hp => by
    have := hp_d j hp; dsimp [dOf, v] at this ⊢; omega
  have hp_mi : ∀ j, (if l.1 + 1 = h then some i else none) = some j →
      iOf (Sum.inr v) = nakShift he (iOf (Sum.inl j)) 1 := fun j hp => by
    rw [hp_i j hp]
  have hup_val : (if hR : l.1 + 1 < h then mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩))
        (Sum.inr v) 1 rfl (by dsimp [dOf, v]; omega)
        (mkUpR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl z) t else 0) -
      ((match hp : (if l.1 + 1 = h then some i else none) with
        | none => (0 : NakMod K (dOf (Sum.inr v)))
        | some j => mkMove (Sum.inl j) (Sum.inr v) 1 (hp_mi j hp) (hp_mv j hp)
            ((-mkUpR (Sum.inl j) (hp_d j hp) (hp_i j hp)) z)) t) =
      ∑ s, if s.1.1 = l.1 then c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v))
        s.1.1 s.2 z t else 0 := by
    by_cases hR : l.1 + 1 < h
    · have hne : l.1 + 1 ≠ h := by omega
      rw [dif_pos hR]
      have hmn0 : (match hp : (if l.1 + 1 = h then some i else none) with
          | none => (0 : NakMod K (dOf (Sum.inr v)))
          | some j => mkMove (Sum.inl j) (Sum.inr v) 1 (hp_mi j hp) (hp_mv j hp)
              ((-mkUpR (Sum.inl j) (hp_d j hp) (hp_i j hp)) z)) = 0 :=
        (by
        split
        · rfl
        · next _ hp_ => cases (if_neg hne).symm.trans hp_)
      rw [hmn0, Pi.zero_apply, sub_zero]
      exact hevalR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl rfl (by dsimp [dOf, v]; omega)
    · have heq : l.1 + 1 = h := by have := l.2; omega
      rw [dif_neg hR]
      have hms0 : (match hp : (if l.1 + 1 = h then some i else none) with
          | none => (0 : NakMod K (dOf (Sum.inr v)))
          | some j => mkMove (Sum.inl j) (Sum.inr v) 1 (hp_mi j hp) (hp_mv j hp)
              ((-mkUpR (Sum.inl j) (hp_d j hp) (hp_i j hp)) z)) =
          mkMove (Sum.inl i) (Sum.inr v) 1 (hp_mi i (if_pos heq)) (hp_mv i (if_pos heq))
            ((-mkUpR (Sum.inl i) (hp_d i (if_pos heq)) (hp_i i (if_pos heq))) z) :=
        (by
        split
        · next hp_ => cases (if_pos heq).symm.trans hp_
        · next _ hp_ => cases Option.some.inj ((if_pos heq).symm.trans hp_); rfl)
      let _ : Module A (NakMod K (dOf (Sum.inl i))) := instMA (Sum.inl i)
      rw [hms0, LinearMap.neg_apply, map_neg, Pi.neg_apply, zero_sub, neg_neg]
      exact hevalR (Sum.inl i) (hp_d i (if_pos heq)) (hp_i i (if_pos heq))
        (hp_mi i (if_pos heq)) (hp_mv i (if_pos heq))
  let wL : 0 < l.1 → NakMod K (dOf (Sum.inr v)) := fun hL =>
    mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩)) (Sum.inr v) 0
      (Fin.ext (by dsimp [iOf, v, nakShift]; rw [Nat.mod_mod]))
      (by dsimp [dOf, v]; omega) (βL hL z)
  have hL_val : (if hL : 0 < l.1 then
      (if !(l.1 + 1 == h) then -(wL hL) else wL hL) t else 0) =
      ∑ s, if s.1.1 < l.1 then c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v))
        s.1.1 s.2 z t else 0 := by
    by_cases hL : 0 < l.1
    · rw [dif_pos hL]
      have hmv : wL hL t =
          (if !(l.1 + 1 == h) then (-1 : K) else 1) *
          ∑ s, if s.1.1 < l.1 then c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v))
            s.1.1 s.2 z t else 0 := by
        refine (mkMove_apply (Sum.inr (nakShift he i 1, ⟨l.1 - 1, hl1⟩))
          (Sum.inr v) 0 (Fin.ext (by dsimp [iOf, v, nakShift]; rw [Nat.mod_mod]))
          (by dsimp [dOf, v]; omega) (βL hL z) t).trans ?_
        rw [Finset.mul_sum]
        by_cases ht : t.1 < l.1
        · rw [dif_pos (by dsimp [dOf]; omega)]
          simp only [βL, LinearMap.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hlt : s.1.1 < l.1
          · rw [dif_pos hlt, if_pos hlt]; dsimp only [LinearMap.smul_apply, Pi.smul_apply,
              smul_eq_mul]; rw [mul_assoc]; rfl
          · rw [dif_neg hlt, if_neg hlt, mul_zero]; rfl
        · rw [dif_neg (by dsimp [dOf]; omega)]; symm
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hlt : s.1.1 < l.1
          · rw [if_pos hlt, mul_eq_zero, mul_eq_zero]; right; right
            change (if h1 : t.1 ≤ s.1.1 then _ else 0) = 0; exact dif_neg (by omega)
          · rw [if_neg hlt, mul_zero]
      by_cases hbn : l.1 + 1 = h <;> simp [hbn, hmv]
    · rw [dif_neg hL]; symm; exact Finset.sum_eq_zero fun s _ => if_neg (by omega)
  have hLHS_eq : (((if hR : l.1 + 1 < h then
        mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr v) 1 rfl (by dsimp [dOf, v]; omega)
          (mkUpR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl z) else 0) +
      (if hL : 0 < l.1 then (if !(l.1 + 1 == h) then -(wL hL) else wL hL) else 0) -
      (match hp : (if l.1 + 1 = h then some i else none) with
        | none => (0 : NakMod K (dOf (Sum.inr v)))
        | some j => mkMove (Sum.inl j) (Sum.inr v) 1 (hp_mi j hp) (hp_mv j hp)
            ((-mkUpR (Sum.inl j) (hp_d j hp) (hp_i j hp)) z))) t) =
      ∑ s, c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v)) s.1.1 s.2 z t := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show ∀ a b c : K, a + b - c = (a - c) + b by intros; abel,
      (by
        by_cases hR : l.1 + 1 < h
        · rw [dif_pos hR, dif_pos hR]
        · rw [dif_neg hR, dif_neg hR]; rfl : (if hR : l.1 + 1 < h then
        mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr v) 1 rfl le_rfl
          (mkUpR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl z) else 0) t =
        if hR : l.1 + 1 < h then
          mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr v) 1 rfl le_rfl
            (mkUpR (Sum.inr (i, ⟨l.1 + 1, hR⟩)) rfl rfl z) t else 0),
      (by
        by_cases hL : 0 < l.1
        · rw [dif_pos hL, dif_pos hL]
        · rw [dif_neg hL, dif_neg hL]; rfl : (if hL : 0 < l.1 then
        (if !(l.1 + 1 == h) then -(wL hL) else wL hL) else 0) t =
        if hL : 0 < l.1 then (if !(l.1 + 1 == h) then -(wL hL) else wL hL) t else 0),
      hup_val, hL_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs12 : s.1.1 < l.1 + 1 := s.1.2
    by_cases hsl : s.1.1 = l.1
    · rw [if_pos hsl, if_neg (by omega), add_zero]
    · rw [if_neg hsl, if_pos (by omega), zero_add]
  have heV_app : (eV.symm c) z t =
      ∑ s, c s * nakShiftHom K he (hd_le x) (hd_le (Sum.inr v)) s.1.1 s.2 z t := by
    simp only [eV, nakHomEquiv, LinearEquiv.coe_symm_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (hLHS_eq.trans heV_app.symm)
  simp only [Pi.add_apply, Pi.sub_apply]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · split_ifs with hR <;> rfl
  · split_ifs with hL <;> rfl

private lemma nakMeshData_exists (K : Type u) [Field K] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) :
    ∃ D : MeshTubeData K (CyclicNakayamaAlgebra K e (h + 1)) e h,
      ∀ (i : Fin e) (l : Fin h),
        let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
        ∀ x : D.obj (Sum.inr (i, l)),
          (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
          (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
          (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0 := by
  classical
  let A := CyclicNakayamaAlgebra K e (h + 1)
  let dOf : Fin e ⊕ (Fin e × Fin h) → ℕ
    | Sum.inl _ => h + 1
    | Sum.inr u => u.2.1 + 1
  let iOf : Fin e ⊕ (Fin e × Fin h) → Fin e
    | Sum.inl i => i
    | Sum.inr u => u.1
  have hd_pos : ∀ x, 0 < dOf x := by rintro (_ | _) <;> exact Nat.succ_pos _
  have hd_le : ∀ x, dOf x ≤ h + 1 := by
    rintro (_ | ⟨_, l⟩)
    · exact le_rfl
    · exact Nat.succ_le_succ (le_of_lt l.2)
  let instAG : ∀ x, AddCommGroup (NakMod K (dOf x)) := fun _ => Pi.addCommGroup
  let instMK : ∀ x, Module K (NakMod K (dOf x)) := fun _ => Pi.module _ _ _
  let instMA : ∀ x, Module A (NakMod K (dOf x)) := fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h),
      Module (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K (dOf x)) :=
    fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h), Module A (NakMod K (dOf x)) :=
    fun x => nakModInst he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h),
      IsScalarTower K (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K (dOf x)) :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let _ : ∀ x : Fin e ⊕ (Fin e × Fin h), IsScalarTower K A (NakMod K (dOf x)) :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let instTw : ∀ x, @IsScalarTower K A (NakMod K (dOf x)) _ (instMA x).toSMul (instMK x).toSMul :=
    fun x => nakModTower he (dOf x) (hd_le x) (iOf x)
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw
  -- Inclusion `F a : NakMod d i →ₗ[A] NakMod (d + a) i` and projection
  -- `G b : NakMod d i →ₗ[A] NakMod (d - b) (i + b)`, combined into
  -- `nakMove : NakMod d₁ i →ₗ[A] NakMod d₂ (nakShift he i b)` when `b ≤ d₁` and `d₁ ≤ d₂ + b`:
  have htop_kill : ∀ (x y : Fin e ⊕ (Fin e × Fin h)),
      let _ := instMA x; let _ := instMA y
      ∀ (g : NakMod K (dOf x) →ₗ[A] NakMod K (dOf y)), ¬ Function.Bijective g →
      ∀ s, s.1.1 + 1 = dOf x → s.1.1 + 1 = dOf y →
        nakHomEquiv K he (hd_pos x) (hd_le x) (hd_le y) (iOf x) (iOf y) g s = 0 :=
    fun x y => nakHom_top_eq_zero K he (hd_pos x) (hd_le x) (hd_le y) (iOf x) (iOf y)
  rcases nakMkMove_exists K he dOf iOf hd_le with ⟨mkMove, mkMove_apply⟩
  -- Assemble via universal `MeshTubeData.toSplitStableTube`:
  exact ⟨
    { he := he
      hh := hh
      obj := fun x => NakMod K (dOf x)
      instAG := instAG
      instModK := instMK
      instModA := instMA
      instTower := instTw
      instFD := fun _ => Module.Finite.pi
      splitLocal := fun x => (nakMod_splitLocal_and_noniso K he).1 (hd_pos x) (hd_le x) (iOf x)
      noniso := fun x y h => by
        rcases (nakMod_splitLocal_and_noniso K he).2 (hd_pos x) (hd_pos y) (hd_le x) (hd_le y)
          (iOf x) (iOf y) h with ⟨hd, hi⟩
        rcases x with i | ⟨i, l⟩ <;> rcases y with j | ⟨j, r⟩ <;> dsimp [dOf, iOf] at hd hi
        · exact congrArg Sum.inl hi
        · omega
        · omega
        · exact congrArg Sum.inr (Prod.ext hi (Fin.ext (by dsimp at hd ⊢; omega)))
      nonzeroHomToProj := fun ⟨i, l⟩ => ⟨i,
        mkMove (Sum.inr (i, l)) (Sum.inl i) 0
          (Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2]))
          (by dsimp [dOf]; omega),
        fun h0 => one_ne_zero (α := K) (by
          let _ : Module A (NakMod K (dOf (Sum.inr (i, l)))) := instMA (Sum.inr (i, l))
          let _ : Module A (NakMod K (dOf (Sum.inl i))) := instMA (Sum.inl i)
          have := congrFun (LinearMap.congr_fun h0 (fun _ => 1)) ⟨0, by dsimp [dOf]; omega⟩
          have h1 := mkMove_apply (Sum.inr (i, l)) (Sum.inl i) 0
            (Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2]))
            (by dsimp [dOf]; omega) (fun _ => 1) ⟨0, by dsimp [dOf]; omega⟩
          rw [this] at h1; simpa [dOf] using h1.symm)⟩
      decomp := fun M _ _ _ _ _ => by
        rcases nakAlgebra_decomp K he (h + 1) (Nat.succ_pos h) M with ⟨N, ds, is, ⟨eM⟩⟩
        let idx : Fin N → Fin e ⊕ (Fin e × Fin h) := fun a =>
          if hlt : (ds a).1 - 1 < h then Sum.inr (is a, ⟨(ds a).1 - 1, hlt⟩)
          else Sum.inl (is a)
        have hdi : ∀ a, dOf (idx a) = (ds a).1 ∧ iOf (idx a) = is a := fun a => by
          have h1 := (ds a).2.1; have h2 := (ds a).2.2; dsimp [idx]
          by_cases hlt : (ds a).1 - 1 < h
          · simp [hlt, dOf, iOf]; omega
          · simp [hlt, dOf, iOf]; omega
        let castMod : ∀ a,
            let _ : Module A (NakMod K (ds a).1) := nakModInst he (ds a).1 (ds a).2.2 (is a)
            let _ : Module A (NakMod K (dOf (idx a))) := instMA (idx a)
            NakMod K (ds a).1 ≃ₗ[A] NakMod K (dOf (idx a)) := fun a => by
          let _ : Module A (NakMod K (ds a).1) := nakModInst he (ds a).1 (ds a).2.2 (is a)
          let _ : Module A (NakMod K (dOf (idx a))) := instMA (idx a)
          rcases hdi a with ⟨hd, hi⟩
          exact
            { toFun := fun f t => f (t.cast hd)
              invFun := fun g t => g (t.cast hd.symm)
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun r f => by
                have aux : ∀ (d₁ d₂ : ℕ) (hd : d₂ = d₁) (i₁ i₂ : Fin e) (hi : i₂ = i₁)
                    (h₁ : d₁ ≤ h + 1) (h₂ : d₂ ≤ h + 1) (f' : Fin d₁ → K) (t : Fin d₂),
                    nakActHom K he d₁ h₁ i₁ r f' (t.cast hd) =
                      nakActHom K he d₂ h₂ i₂ r (fun s => f' (s.cast hd)) t := by
                  rintro _ _ rfl _ _ rfl _ _ _ _; rfl
                exact funext fun t => aux _ _ hd _ _ hi (ds a).2.2 (hd_le (idx a)) f t }
        let _ : ∀ a : Fin N,
            Module (CyclicNakayamaAlgebra K e (h + 1)) (NakMod K (ds a).1) :=
          fun a => nakModInst he (ds a).1 (ds a).2.2 (is a)
        exact ⟨N, idx, ⟨eM.trans
          { toFun := fun g a => castMod a (g a)
            invFun := fun g a => (castMod a).symm (g a)
            left_inv := fun g => funext fun a => (castMod a).left_inv (g a)
            right_inv := fun g => funext fun a => (castMod a).right_inv (g a)
            map_add' := fun g₁ g₂ => funext fun a => (castMod a).map_add _ _
            map_smul' := fun r g => funext fun a => (castMod a).map_smul r (g a) }⟩⟩
      faithful_iff := fun {N} idx => by
        let dOf' : Fin e ⊕ (Fin e × Fin h) → ℕ := fun x =>
          match x with | Sum.inl _ => h + 1 | Sum.inr (_, l) => l.1 + 1
        let iOf' : Fin e ⊕ (Fin e × Fin h) → Fin e := fun x =>
          match x with | Sum.inl i => i | Sum.inr (i, _) => i
        have hd' : ∀ x, dOf' x ≤ h + 1 := by rintro (_ | ⟨_, l⟩) <;> dsimp [dOf'] <;> omega
        let _ : ∀ a : Fin N, Module A (NakMod K (dOf' (idx a))) :=
          fun a => nakModInst he (dOf' (idx a)) (hd' (idx a)) (iOf' (idx a))
        have hf := nakTube_faithful_iff (h := h) (N := N) K he idx
        have hcast : ∀ a : Fin N, dOf (idx a) = dOf' (idx a) := fun a => by cases idx a <;> rfl
        let cM : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ → NakMod K n₁ → NakMod K n₂
          | _, _, rfl, v => v
        have htr1 : ∀ (z : Fin e ⊕ (Fin e × Fin h)) (hc : dOf z = dOf' z)
            (a₁ a₂ : A) (v : NakMod K (dOf z)),
            (let _ : Module A (NakMod K (dOf' z)) := nakModInst he (dOf' z) (hd' z) (iOf' z)
             a₁ • cM hc v = a₂ • cM hc v) →
            (let _ : Module A (NakMod K (dOf z)) := instMA z; a₁ • v = a₂ • v) := by
          rintro (_ | _) _ _ _ _; exacts [id, id]
        have htr2 : ∀ (z : Fin e ⊕ (Fin e × Fin h)) (hc : dOf' z = dOf z)
            (a₁ a₂ : A) (v : NakMod K (dOf' z)),
            (let _ : Module A (NakMod K (dOf z)) := instMA z
             a₁ • cM hc v = a₂ • cM hc v) →
            (let _ : Module A (NakMod K (dOf' z)) := nakModInst he (dOf' z) (hd' z) (iOf' z)
             a₁ • v = a₂ • v) := by
          rintro (_ | _) _ _ _ _; exacts [id, id]
        exact Iff.trans ⟨fun ⟨h1⟩ => ⟨fun {a₁ a₂} ha => h1 fun g => funext fun a =>
            htr1 (idx a) (hcast a) a₁ a₂ (g a) (congrFun (ha fun b => cM (hcast b) (g b)) a)⟩,
          fun ⟨h1⟩ => ⟨fun {a₁ a₂} ha => h1 fun g => funext fun a =>
            htr2 (idx a) (hcast a).symm a₁ a₂ (g a)
              (congrFun (ha fun b => cM (hcast b).symm (g b)) a)⟩⟩ hf
      cartan_det := nakTube_cartanDet_eq_one K he hh dOf (by rintro (_ | _) <;> rfl)
        iOf (by rintro (_ | _) <;> rfl) _ fun x y => by
          classical
          let _ : Module A (NakMod K (dOf x)) := instMA x
          let _ : Module A (NakMod K (dOf y)) := instMA y
          let _ : IsScalarTower K A (NakMod K (dOf y)) := instTw y
          exact congrArg (Nat.cast : ℕ → ℤ)
            ((LinearEquiv.finrank_eq (nakHomEquiv K he (hd_pos x) (hd_le x) (hd_le y)
              (iOf x) (iOf y))).trans (by rw [Module.finrank_pi, Fintype.card_subtype]))
      radProj := fun i => by
        let _ : Module A (NakMod K (dOf (Sum.inl i))) := instMA (Sum.inl i)
        let _ : IsScalarTower K A (NakMod K (dOf (Sum.inl i))) := instTw (Sum.inl i)
        let _ : Module A (NakMod K (dOf (Sum.inr (nakShift he i 1, ⟨h - 1, by omega⟩)))) :=
          instMA (Sum.inr (nakShift he i 1, ⟨h - 1, by omega⟩))
        let u : Fin e × Fin h := (nakShift he i 1, ⟨h - 1, Nat.sub_lt hh Nat.one_pos⟩)
        let π₀ : NakMod K (dOf (Sum.inl i)) →ₗ[A] NakMod K (dOf (Sum.inr u)) :=
          mkMove (Sum.inl i) (Sum.inr u) 1 rfl (by dsimp [dOf, u]; omega)
        refine ⟨u, π₀, fun g => ⟨fun t => if ht : 0 < t.1 then
          g ⟨t.1 - 1, by have := t.2; dsimp [dOf, u] at this ⊢; omega⟩ else 0, funext fun t => by
            exact (mkMove_apply (Sum.inl i) (Sum.inr u) 1 rfl
              (by dsimp [dOf, u]; omega) _ t).trans
              (by rw [dif_pos (by have := t.2; dsimp [dOf, u] at this ⊢; omega)]
                  dsimp only; rw [dif_pos (Nat.succ_pos _)]; rfl)⟩,
          fun y g hnb => ?_⟩
        let eI := nakHomEquiv K he (hd_pos (Sum.inl i)) (hd_le (Sum.inl i)) (hd_le y) i (iOf y)
        let eU := nakHomEquiv K he (hd_pos (Sum.inr u)) (hd_le (Sum.inr u)) (hd_le y)
          (nakShift he i 1) (iOf y)
        let c := eI g
        let _ : Module A (NakMod K (dOf y)) := instMA y
        let _ : IsScalarTower K A (NakMod K (dOf y)) := instTw y
        have htop_zero : ∀ s : {s : Fin (dOf y) //
            nakValidShift he (h + 1) (dOf y) i (iOf y) s.1},
            s.1.1 = h → c s = 0 := fun s hsh =>
          htop_kill (Sum.inl i) y g hnb s (by dsimp [dOf]; omega)
            (by have := s.1.2; have := hd_le y; omega)
        have hdu : dOf (Sum.inr u) = h := by dsimp [dOf, u]; omega
        let toI : ∀ s : Fin (dOf y), nakValidShift he (dOf (Sum.inr u)) (dOf y)
            (nakShift he i 1) (iOf y) s.1 → nakValidShift he (h + 1) (dOf y) i (iOf y) s.1 :=
          fun s hs => ⟨by have := hs.1; dsimp [dOf, u] at this ⊢; omega, hs.2.1, Fin.ext (by
            have h2 := congrArg Fin.val hs.2.2; dsimp [nakShift] at h2 ⊢; rw [hdu] at h2
            simpa [Nat.mod_add_mod, add_assoc, show 1 + (h - 1) = h by omega] using h2)⟩
        refine ⟨eU.symm (fun s => c ⟨s.1, toI s.1 s.2⟩), LinearMap.ext fun f => funext fun t => ?_⟩
        refine Eq.trans ?_ (congrFun (LinearMap.congr_fun (eI.symm_apply_apply g) f) t)
        have hevSum : ∀ (z : Fin e ⊕ (Fin e × Fin h))
            (k : {s : Fin (dOf y) // nakValidShift he (dOf z) (dOf y) (iOf z) (iOf y) s.1} → K)
            (f' : NakMod K (dOf z)),
            (let _ := instMA z; let _ := instMA y
             (nakHomEquiv K he (hd_pos z) (hd_le z) (hd_le y) (iOf z) (iOf y)).symm k f' t) =
              ∑ s, k s * (if h1 : t.1 ≤ s.1.1 then
                f' ⟨dOf z - 1 - (s.1.1 - t.1), by have := s.2.1; omega⟩ else 0) :=
          fun z k f' => by
            let _ : Module A (NakMod K (dOf z)) := instMA z
            change (∑ s, k s • nakShiftHom K he (hd_le z) (hd_le y) s.1.1 s.2) f' t = _
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, nakShiftHom, LinearMap.coe_mk, AddHom.coe_mk]
        refine (hevSum (Sum.inr u) (fun s => c ⟨s.1, toI s.1 s.2⟩) (π₀ f)).trans
          (Eq.trans ?_ (hevSum (Sum.inl i) c f).symm)
        change (∑ s : {s : Fin (dOf y) // nakValidShift he (dOf (Sum.inr u)) (dOf y)
            (nakShift he i 1) (iOf y) s.1}, c ⟨s.1, toI s.1 s.2⟩ *
              (if h1 : t.1 ≤ s.1.1 then π₀ f ⟨dOf (Sum.inr u) - 1 - (s.1.1 - t.1), _⟩ else 0)) =
          ∑ s : {s : Fin (dOf y) // nakValidShift he (h + 1) (dOf y) i (iOf y) s.1},
            c s * (if h1 : t.1 ≤ s.1.1 then f ⟨h + 1 - 1 - (s.1.1 - t.1), _⟩ else 0)
        have hterm : ∀ s : {s : Fin (dOf y) // nakValidShift he (dOf (Sum.inr u)) (dOf y)
            (nakShift he i 1) (iOf y) s.1},
            (if h1 : t.1 ≤ s.1.1 then π₀ f ⟨dOf (Sum.inr u) - 1 - (s.1.1 - t.1),
              by have := s.2.1; omega⟩ else 0) =
            (if h1 : t.1 ≤ s.1.1 then f ⟨h + 1 - 1 - (s.1.1 - t.1),
              by have hs2 : s.1.1 < dOf (Sum.inr u) := s.2.1
                 have hdu' : dOf (Sum.inr u) = h := hdu; dsimp [dOf]; omega⟩
              else 0) := fun s => by
          split_ifs with h1
          · refine (mkMove_apply (Sum.inl i) (Sum.inr u) 1 rfl
              (by have : dOf (Sum.inr u) = h := hdu; dsimp [dOf] at *; omega) f _).trans ?_
            have hs1 : s.1.1 < h := by have := s.2.1; omega
            have hlt1 : dOf (Sum.inr u) - 1 - (s.1.1 - t.1) + 1 < dOf (Sum.inl i) := by
              dsimp [dOf]; omega
            rw [dif_pos hlt1]
            exact congrArg f (Fin.ext (show dOf (Sum.inr u) - 1 - (s.1.1 - t.1) + 1 =
              h + 1 - 1 - (s.1.1 - t.1) by omega))
          · rfl
        simp_rw [hterm]; symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s :
          {s : Fin (dOf y) // nakValidShift he (h + 1) (dOf y) i (iOf y) s.1} => s.1.1 < h)]
        rw [add_comm, Finset.sum_eq_zero (fun s hs => by
            have hn : ¬ s.1.1 < h := (Finset.mem_filter.mp hs).2
            rw [htop_zero s (by have := s.2.1; omega), zero_mul]), zero_add]
        exact Finset.sum_bij (fun s hs => ⟨s.1,
            by have := (Finset.mem_filter.mp hs).2; omega,
            s.1.2, Fin.ext (by
              have h2 := congrArg Fin.val s.2.2.2; dsimp [nakShift] at h2 ⊢; rw [hdu]
              simpa [Nat.mod_add_mod, add_assoc, show 1 + (h - 1) = h by omega] using h2)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (congrArg (fun z => z.1) h))
          (fun s _ => ⟨⟨s.1, toI s.1 s.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have hs2 : s.1.1 < dOf (Sum.inr u) := s.2.1
                 change s.1.1 < h; omega⟩, rfl⟩)
          (fun _ _ => rfl)
      fR := fun i l l' hl' => mkMove (Sum.inr (i, l)) (Sum.inr (i, l')) 0
        (Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2])) (by dsimp [dOf]; omega)
      fL := fun i l hL => mkMove (Sum.inr (i, l))
        (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩)) 1 rfl
        (by dsimp [dOf]; omega)
      pMid := fun u => if u.2.1 + 1 = h then some u.1 else none
      fP := fun ⟨i, l⟩ j hp => mkMove (Sum.inr (i, l)) (Sum.inl j) 0
        (by have hji : i = j := by
              dsimp only at hp; split_ifs at hp; exact Option.some.inj hp
            subst hji; exact Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2]))
        (by dsimp [dOf]; omega)
      gP := fun ⟨i, l⟩ j hp => mkMove (Sum.inl j) (Sum.inr (nakShift he i 1, l)) 1
        (by have hji : i = j := by
              dsimp only at hp; split_ifs at hp; exact Option.some.inj hp
            subst hji; rfl)
        (by have : l.1 + 1 = h := by by_contra h1; simp [h1] at hp
            dsimp [dOf]; omega)
      meshNeg := fun u => !(u.2.1 + 1 == h)
      mesh_surj := fun i l z => by
        refine ⟨fun hR t => if ht : 0 < t.1 then z ⟨t.1 - 1, by
            have := t.2; dsimp [dOf] at this ⊢; omega⟩ else 0,
          fun _ _ => 0,
          fun j hp t => if ht : 0 < t.1 then -z ⟨t.1 - 1, by
            have : l.1 + 1 = h := by dsimp only at hp; split_ifs at hp with h1; exact h1
            have := t.2; dsimp [dOf] at this ⊢; omega⟩ else 0, funext fun t => ?_⟩
        have h0fn : ∀ n, (fun _ : Fin n => (0 : K)) = 0 := fun _ => rfl
        simp only [h0fn, map_zero, neg_zero, ite_self]
        have ht2 := t.2; dsimp [dOf] at ht2
        by_cases hR : l.1 + 1 < h
        · have hne : l.1 + 1 ≠ h := by omega
          have hsub0 : ∀ (a : K) (o : Option (Fin e)) (fn : (j : Fin e) → o = some j →
              Fin (dOf (Sum.inr (nakShift he i 1, l))) → K), o = none →
              a - (match hp : o with
                | none => 0
                | some j => fn j hp) t = a := by
            rintro a _ fn rfl; exact sub_zero a
          simp only [dite_eq_ite, ite_self, add_zero, hR, ↓reduceDIte, Pi.sub_apply]
          refine (hsub0 _ _ _ (if_neg hne)).trans ?_
          refine ((mkMove_apply (Sum.inr (i, ⟨l.1 + 1, hR⟩))
            (Sum.inr (nakShift he i 1, ⟨l.1 + 1 - 1, by omega⟩))
            1 rfl (by dsimp [dOf]; omega) _ t).trans
            (dif_pos (by dsimp [dOf]; omega))).trans ?_
          rw [dif_pos (Nat.succ_pos t.1)]
          exact congrArg z (Fin.ext (Nat.add_sub_cancel t.1 1))
        · have heq : l.1 + 1 = h := by have := l.2; omega
          have hneg1 : ∀ (o : Option (Fin e)) (fn : (j : Fin e) → o = some j →
              Fin (dOf (Sum.inr (nakShift he i 1, l))) → K) (ho : o = some i),
              -((match hp : o with
                | none => 0
                | some j => fn j hp) t) = -(fn i ho t) := by
            rintro _ fn rfl; rfl
          simp only [dite_eq_ite, ite_self, add_zero, hR, ↓reduceDIte, Pi.sub_apply,
            Pi.zero_apply, zero_sub]
          refine (hneg1 _ _ (if_pos heq)).trans ?_
          refine (congrArg Neg.neg ((mkMove_apply (Sum.inl i)
            (Sum.inr (nakShift he i 1, l)) 1 rfl (by dsimp [dOf]; omega) _ t).trans
            (dif_pos (by dsimp [dOf]; omega)))).trans ?_
          rw [dif_pos (Nat.succ_pos t.1), neg_neg]
          exact congrArg z (Fin.ext (Nat.add_sub_cancel t.1 1))
      mesh_comp := fun i l x => funext fun t => by
        have ht2 : t.1 < l.1 + 1 := t.2
        have evRL : ∀ (z : Fin e ⊕ (Fin e × Fin h)) (v : Fin e ⊕ (Fin e × Fin h))
            (hdz : dOf z = l.1 + 2) (hdv : dOf v = l.1 + 1) p1 p2 q1 q2 (s : Fin (dOf v)),
            mkMove z v 1 q1 q2 (mkMove (Sum.inr (i, l)) z 0 p1 p2 x) s =
              if hs : s.1 + 1 < l.1 + 1 then x ⟨s.1 + 1, hs⟩ else 0 :=
          fun z v hdz hdv p1 p2 q1 q2 s => by
            refine (mkMove_apply z v 1 q1 q2 _ s).trans ?_
            rw [dif_pos (by rw [hdz]; omega)]
            exact (mkMove_apply (Sum.inr (i, l)) z 0 p1 p2 x _).trans (by
              have hdil : dOf (Sum.inr (i, l)) = l.1 + 1 := rfl
              by_cases hs : s.1 + 1 < l.1 + 1
              · have hs' : s.1 + 1 < dOf (Sum.inr (i, l)) := hs
                simp only [hs, hs', ↓reduceDIte]
              · have hs' : ¬ s.1 + 1 < dOf (Sum.inr (i, l)) := hs
                simp only [hs, hs', ↓reduceDIte])
        have evLR : ∀ (hL : 0 < l.1) (w : Fin e ⊕ (Fin e × Fin h)) (hdw : dOf w = l.1)
            (v : Fin e ⊕ (Fin e × Fin h)) (hdv : dOf v = l.1 + 1) p1 p2 q1 q2 (s : Fin (dOf v)),
              mkMove w v 0 q1 q2 (mkMove (Sum.inr (i, l)) w 1 p1 p2 x) s =
                if hs : s.1 + 1 < l.1 + 1 then x ⟨s.1 + 1, hs⟩ else 0 :=
          fun hL w hdw v hdv p1 p2 q1 q2 s => by
            refine (mkMove_apply w v 0 q1 q2 _ s).trans ?_
            by_cases hs : s.1 < l.1
            · rw [dif_pos (by omega)]
              refine (mkMove_apply (Sum.inr (i, l)) w 1 p1 p2 x _).trans ?_
              have hs1 : s.1 + 1 < dOf (Sum.inr (i, l)) := by dsimp [dOf]; omega
              have hs1' : s.1 + 1 < l.1 + 1 := hs1
              simp only [hs1, hs1', ↓reduceDIte]
            · rw [dif_neg (by omega), dif_neg (by omega)]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        by_cases hR : l.1 + 1 < h
        · have hne : l.1 + 1 ≠ h := by omega
          have hmn : (!(l.1 + 1 == h)) = true := by simp [hne]
          simp only [hR, hmn, ↓reduceDIte, ↓reduceIte]
          have hsub0 : ∀ (o : Option (Fin e))
              (fn : ∀ j, o = some j → Fin (l.1 + 1) → K), o = none →
              (match hp : o with
                | none => (0 : Fin (l.1 + 1) → K)
                | some j => fn j hp) t = 0 := by rintro _ _ rfl; rfl
          refine sub_eq_zero.mpr (Eq.trans ?_ (hsub0 _ _ (if_neg hne)).symm)
          have hE : (mkMove (Sum.inr (i, ⟨l.1 + 1, hR⟩))
              (Sum.inr (nakShift he i 1, l)) 1 rfl (by dsimp [dOf]; omega))
              ((mkMove (Sum.inr (i, l)) (Sum.inr (i, ⟨l.1 + 1, hR⟩)) 0
                (Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2]))
                (by dsimp [dOf]; omega)) x) t =
              if hs : t.1 + 1 < l.1 + 1 then x ⟨t.1 + 1, hs⟩ else 0 :=
            evRL (Sum.inr (i, ⟨l.1 + 1, hR⟩)) (Sum.inr (nakShift he i 1, l))
              (show dOf (Sum.inr (i, ⟨l.1 + 1, hR⟩)) = l.1 + 2 from rfl)
              (show dOf (Sum.inr (nakShift he i 1, l)) = l.1 + 1 from rfl)
              (Fin.ext (by simp [iOf, nakShift, Nat.mod_eq_of_lt i.2]))
              (by dsimp [dOf]; omega) rfl (by dsimp [dOf]; omega) t
          by_cases hL : 0 < l.1
          · rw [dif_pos hL, Pi.neg_apply]
            have hL' : (mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩))
                (Sum.inr (nakShift he i 1, l)) 0
                (Fin.ext (by simp [iOf, nakShift]))
                (by dsimp [dOf]; omega))
                ((mkMove (Sum.inr (i, l)) (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩)) 1
                  rfl (by dsimp [dOf]; omega)) x) t =
                if hs : t.1 + 1 < l.1 + 1 then x ⟨t.1 + 1, hs⟩ else 0 :=
              evLR hL (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩))
                (by dsimp [dOf]; omega) (Sum.inr (nakShift he i 1, l)) rfl
                rfl (by dsimp [dOf]; omega)
                (Fin.ext (by simp [iOf, nakShift]))
                (by dsimp [dOf]; omega) t
            exact add_neg_eq_zero.mpr (hE.trans hL'.symm)
          · rw [dif_neg hL, Pi.zero_apply, add_zero]
            have ht2 : t.1 < l.1 + 1 := t.2
            exact hE.trans (dif_neg (by omega))
        · have heq : l.1 + 1 = h := by have := l.2; omega
          simp only [Pi.zero_apply, heq, lt_self_iff_false,
            beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
            zero_add]
          have hi0 : i = nakShift he i 0 :=
            Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt i.2])
          have hE : (mkMove (Sum.inl i) (Sum.inr (nakShift he i 1, l)) 1
              rfl (by dsimp [dOf]; omega))
              ((mkMove (Sum.inr (i, l)) (Sum.inl i) 0
                hi0 (by dsimp [dOf]; omega)) x) t =
              if hs : t.1 + 1 < l.1 + 1 then x ⟨t.1 + 1, hs⟩ else 0 :=
            evRL (Sum.inl i) (Sum.inr (nakShift he i 1, l))
              (show dOf (Sum.inl i) = l.1 + 2 by dsimp [dOf]; omega)
              (show dOf (Sum.inr (nakShift he i 1, l)) = l.1 + 1 from rfl)
              hi0 (by dsimp [dOf]; omega) rfl (by dsimp [dOf]; omega) t
          have hsub1 : ∀ (o : Option (Fin e))
              (fn : ∀ j, o = some j → Fin (l.1 + 1) → K) (j₀ : Fin e) (ho : o = some j₀),
              (match hp : o with
                | none => (0 : Fin (l.1 + 1) → K)
                | some j => fn j hp) t = fn j₀ ho t := by rintro _ _ _ rfl; rfl
          refine sub_eq_zero.mpr (Eq.trans ?_ (hsub1 _ _ i (if_pos heq)).symm)
          by_cases hL : 0 < l.1
          · rw [dif_pos hL]
            have hL' : (mkMove (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩))
                (Sum.inr (nakShift he i 1, l)) 0
                (Fin.ext (by simp [iOf, nakShift]))
                (by dsimp [dOf]; omega))
                ((mkMove (Sum.inr (i, l)) (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩))
                  1 rfl (by dsimp [dOf]; omega)) x) t =
                if hs : t.1 + 1 < l.1 + 1 then x ⟨t.1 + 1, hs⟩ else 0 :=
              evLR hL (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by omega⟩))
                (by dsimp [dOf]; omega) (Sum.inr (nakShift he i 1, l)) rfl
                rfl (by dsimp [dOf]; omega)
                (Fin.ext (by simp [iOf, nakShift]))
                (by dsimp [dOf]; omega) t
            exact hL'.trans hE.symm
          · rw [dif_neg hL, Pi.zero_apply]
            exact (hE.trans (dif_neg (by have := t.2; omega))).symm
      mesh_exact := nakMesh_exact K he dOf iOf rfl rfl hd_le mkMove mkMove_apply
      mesh_left := nakMesh_left K he dOf iOf rfl rfl hd_le mkMove mkMove_apply
      mesh_right := nakMesh_right K he dOf iOf rfl rfl hd_le mkMove mkMove_apply },
    by
      have hinj : ∀ (i : Fin e) (l : Fin h) (x : NakMod K (dOf (Sum.inr (i, l)))),
          (∀ hR : l.1 + 1 < h,
            mkMove (Sum.inr (i, l)) (Sum.inr (i, ⟨l.1 + 1, hR⟩)) 0
              (Fin.ext (by simp only [iOf, nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
              (by dsimp only [dOf]; omega) x = 0) →
          (∀ hL : 0 < l.1,
            mkMove (Sum.inr (i, l))
              (Sum.inr (nakShift he i 1, ⟨l.1 - 1, by have := l.2; omega⟩)) 1 rfl
              (by dsimp only [dOf]; omega) x = 0) →
          (∀ j (hp : (if l.1 + 1 = h then some i else none) = some j),
            mkMove (Sum.inr (i, l)) (Sum.inl j) 0
              (by split_ifs at hp; cases Option.some.inj hp
                  exact Fin.ext (by simp only [iOf, nakShift, add_zero, Nat.mod_eq_of_lt i.2]))
              (by dsimp only [dOf]; omega) x = 0) → x = 0 :=
        fun i l x hR _ hP => funext fun t : Fin (l.1 + 1) => by
          by_cases hr : l.1 + 1 < h
          · have h1 := congrFun (hR hr) ⟨t.1, Nat.lt_succ_of_lt t.2⟩
            rw [mkMove_apply, dif_pos (show t.1 + 0 < l.1 + 1 by omega)] at h1; exact h1
          · have heq : l.1 + 1 = h := by have := l.2; omega
            have h1 := congrFun (hP i (if_pos heq)) ⟨t.1, by dsimp only [dOf]; omega⟩
            rw [mkMove_apply, dif_pos (show t.1 + 0 < l.1 + 1 by omega)] at h1; exact h1
      exact hinj⟩

lemma nakSplitStableTube_nonempty (K : Type u) [Field K] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) :
    Nonempty (SplitStableTube K (CyclicNakayamaAlgebra K e (h + 1)) e h) := by
  rcases nakMeshData_exists K he hh with ⟨D, hinj⟩
  exact ⟨D.toSplitStableTube hinj⟩

/-- Canonical `SplitStableTube` of `CyclicNakayamaAlgebra K e (h + 1)`. -/
noncomputable def nakSplitStableTube (K : Type u) [Field K] {e h : ℕ}
    (he : 0 < e) (hh : 0 < h) :
    SplitStableTube K (CyclicNakayamaAlgebra K e (h + 1)) e h :=
  (nakSplitStableTube_nonempty K he hh).some

/-- Base case `L = 1` (including `K[X]/(X^1) ≅ K`): `CyclicNakayamaAlgebra K e 1 ≅ K^e` is
semisimple and unimodularly great (every faithful f.d. module has `det C = 1` and `gldim = 0`). -/
private def NakSimp (K : Type u) (_ : ℕ) : Type u := Fin 1 → K

lemma cyclicNakayama_loewyOne_unimodularGreat (K : Type u) [Field K] {e : ℕ} (he : 0 < e) :
    IsGreatAlgebra K (CyclicNakayamaAlgebra K e 1) ∧
    IsUnimodularGreatAlgebra K (CyclicNakayamaAlgebra K e 1) := by
  let A := CyclicNakayamaAlgebra K e 1
  let S : Fin e → Type u := fun i => NakSimp K i.1
  let instAG : ∀ i : Fin e, AddCommGroup (S i) := fun _ => Pi.addCommGroup
  let instMK : ∀ i : Fin e, Module K (S i) := fun _ => Pi.module _ _ _
  let instMA : ∀ i : Fin e, Module A (S i) := fun i => nakModInst he 1 le_rfl i
  let instTw : ∀ i : Fin e, @IsScalarTower K A (S i) _ (instMA i).toSMul (instMK i).toSMul :=
    fun i => nakModTower he 1 le_rfl i
  let instFD : ∀ i : Fin e,
      @Module.Finite K (S i) _ (instAG i).toAddCommMonoid (instMK i) :=
    fun _ => inferInstanceAs (FiniteDimensional K (Fin 1 → K))
  let _ := instAG; let _ := instMK; let _ := instMA; let _ := instTw; let _ := instFD
  let _ : ∀ i j : Fin e, Module K (S i →ₗ[A] S j) := fun _ _ => LinearMap.module
  let _ : ∀ i j : Fin e, FiniteDimensional K (S i →ₗ[A] S j) := fun i j =>
    Module.Finite.equiv (nakHomEquiv K he Nat.one_pos le_rfl le_rfl i j).symm
  have hall : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module A M]
      [IsScalarTower K A M] [FiniteDimensional K M], FaithfulSMul A M →
      HasFiniteGlobalDim (Module.End A M) ∧ HasCartanDet K (Module.End A M) 1 := by
    intro M _ _ _ _ _ hfaith
    rcases nakAlgebra_decomp K he 1 Nat.one_pos M with ⟨N, ds, is, ⟨eM⟩⟩
    have hd1 : ∀ a, (ds a).1 = 1 := fun a => by have := (ds a).2.1; have := (ds a).2.2; omega
    let _ : ∀ a : Fin N, Module A (NakMod K (ds a).1) :=
      fun a => nakModInst he (ds a).1 (ds a).2.2 (is a)
    let _ : ∀ a : Fin N, Module (CyclicNakayamaAlgebra K e 1) (NakMod K (ds a).1) :=
      fun a => nakModInst he (ds a).1 (ds a).2.2 (is a)
    let _ : Module A (∀ a : Fin N, S (is a)) := @Pi.module _ _ _ _ _ fun a => instMA (is a)
    let eM' : M ≃ₗ[A] ∀ a : Fin N, S (is a) :=
      { toFun := fun m a t => eM m a (t.cast (hd1 a).symm)
        invFun := fun g => eM.symm (fun a t => g a (t.cast (hd1 a)))
        left_inv := fun m => eM.symm_apply_apply m
        right_inv := fun g => by dsimp only; rw [eM.apply_symm_apply]; rfl
        map_add' := fun m₁ m₂ => funext fun a => funext fun t => by
          change eM (m₁ + m₂) a _ = eM m₁ a _ + eM m₂ a _; rw [eM.map_add]; rfl
        map_smul' := fun r m => funext fun a => funext fun t => by
          have hm := congrFun (congrFun (eM.map_smul r m) a) (t.cast (hd1 a).symm)
          refine hm.trans ?_
          have aux : ∀ (d : ℕ) (hd : d = 1) (h' : d ≤ 1) (f : Fin d → K) (s : Fin 1),
              nakActHom K he d h' (is a) r f (s.cast hd.symm) =
                nakActHom K he 1 le_rfl (is a) r (fun q => f (q.cast hd.symm)) s := by
            rintro _ rfl _ _ _; rfl
          exact aux (ds a).1 (hd1 a) (ds a).2.2 (eM m a) t }
    have hsurj : Function.Surjective is := fun i => by
      by_contra hni
      have hne0 : nakIdem K e 1 i ≠ 0 := fun h0 => by
        let c : Fin e → Fin 1 → K := fun j _ => if j = i then 1 else 0
        have hs : (∑ j, ∑ k, c j k • nakPath K e 1 k.1 j) = 0 := by
          simp [c, (nakAlgebra_rels K he).2.2.2.2.2.2.1, h0]
        exact one_ne_zero (α := K) (by
          simpa [c] using congrFun (congrFun ((nakAlgebra_span_and_indep K he Nat.one_pos).2 c hs)
            i) 0)
      refine hne0 (hfaith.eq_of_smul_eq_smul fun m => eM'.injective (by
        rw [eM'.map_smul, zero_smul, map_zero]; funext a t
        have hid : ((nakIdem K e 1 i • eM' m) a t : K) =
            (if nakShift he (is a) t.1 = i then eM' m a t else 0) := by
          change nakActHom K he 1 le_rfl (is a) (nakIdem K e 1 i) (eM' m a) t = _
          simp [nakActHom, nakIdem, RingQuot.liftAlgHom_mkAlgHom_apply,
            FreeAlgebra.lift_ι_apply]
        rw [hid]
        rw [Subsingleton.elim t 0, Fin.val_zero, show nakShift he (is a) 0 = is a from
          Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt (is a).2]),
          if_neg (fun h => hni ⟨a, h⟩)]; rfl))
    have hloc : ∀ i : Fin e, IsSplitLocalAlg K (Module.End A (S i)) :=
      fun i => (nakMod_splitLocal_and_noniso K he).1 Nat.one_pos le_rfl i
    have hni : ∀ i j : Fin e, Nonempty (S i ≃ₗ[A] S j) → i = j :=
      fun i j h => ((nakMod_splitLocal_and_noniso K he).2 Nat.one_pos Nat.one_pos
        le_rfl le_rfl i j h).2
    have hhom : ∀ i j : Fin e, Module.finrank K (S i →ₗ[A] S j) =
        if i = j then 1 else 0 := fun i j => by
      classical
      let eq0 : (S i →ₗ[A] S j) ≃ₗ[K]
          ({s : Fin 1 // nakValidShift he 1 1 i j s.1} → K) :=
        nakHomEquiv K he Nat.one_pos le_rfl le_rfl i j
      have hsh : ∀ k : Fin e, nakShift he k 0 = k :=
        fun k => Fin.ext (by simp [nakShift, Nat.mod_eq_of_lt k.2])
      rw [LinearEquiv.finrank_eq eq0, Module.finrank_pi, Fintype.card_subtype,
        Finset.card_filter, Fin.sum_univ_one]
      by_cases hij : i = j <;> simp [nakValidShift, hsh, hij, eq_comm]
    have hcd := hasCartanDet_end_of_splitDecomp (K := K) (A := A) (X := S) hloc hni is hsurj eM'
    have hmat : (Matrix.of fun i j : Fin e =>
        (Module.finrank K (S i →ₗ[A] S j) : ℤ)) = 1 := by
      ext i j; simp [hhom, Matrix.one_apply]
    rw [hmat, Matrix.det_one] at hcd
    let B := ∀ i : Fin e, S i
    let Λ := Module.End A B
    have hgdB : HasFiniteGlobalDim Λ := by
      let idem : Fin e → Λ := fun i =>
        (LinearMap.single A S i).comp (LinearMap.proj i)
      have hidem : ∀ i, IsIdempotentElem (idem i) := fun i =>
        LinearMap.ext fun g => funext fun j => by
          change Pi.single (M := S) i (Pi.single (M := S) i (g i) i) j =
            Pi.single (M := S) i (g i) j
          rw [Pi.single_eq_same]
      have horth : ∀ i j, i ≠ j → idem i * idem j = 0 := fun i j hne =>
        LinearMap.ext fun g => funext fun k => by
          change Pi.single (M := S) i (Pi.single (M := S) j (g j) i) k = 0
          rw [Pi.single_eq_of_ne hne, Pi.single_zero, Pi.zero_apply]
      have hsum1 : (∑ i, idem i) = 1 := LinearMap.ext fun g => funext fun j => by
        rw [LinearMap.sum_apply, Finset.sum_apply]
        exact (Finset.sum_eq_single j
          (fun i _ hi => Pi.single_eq_of_ne (M := S) (Ne.symm hi) _)
          (fun h => absurd (Finset.mem_univ j) h)).trans (Pi.single_eq_same (M := S) j (g j))
      -- `Λ` has zero radical: any `f ∈ Λ` is diagonal `f g i = c_i • g i`.
      have hdiag : ∀ f : Λ, f = ∑ i : Fin e,
          (f (fun _ _ => 1) i 0) • idem i := fun f => by
        apply LinearMap.ext; intro g; funext i t; rw [Subsingleton.elim t 0]
        have hg : g = ∑ j : Fin e, LinearMap.single A S j (g j) :=
          funext fun k => by
            symm; change (∑ j : Fin e, Pi.single (M := S) j (g j)) k = g k
            rw [Finset.sum_apply, Finset.sum_eq_single k
              (fun j _ hj => Pi.single_eq_of_ne (M := S) (Ne.symm hj) _)
              (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same (M := S)]
        have hoff : ∀ j, j ≠ i →
            f (LinearMap.single A S j (g j)) i = 0 := fun j hji => by
          let φ : S j →ₗ[A] S i := (LinearMap.proj i).comp (f.comp (LinearMap.single A S j))
          have _ : Subsingleton (S j →ₗ[A] S i) :=
            Module.finrank_zero_iff.mp (by rw [hhom j i, if_neg hji])
          have h0 : φ = 0 := Subsingleton.elim φ 0
          exact LinearMap.congr_fun h0 (g j)
        have hlin : f (LinearMap.single A S i (g i)) i 0 =
            f (fun _ _ => 1) i 0 * g i 0 := by
          have hgi : g i = g i 0 • (fun _ : Fin 1 => (1 : K)) :=
            funext fun r => by rw [Subsingleton.elim r 0]; simp
          let oneS : B := fun _ _ => 1
          have h1 : f oneS i = f (LinearMap.single A S i (oneS i)) i := by
            have h1s : oneS = ∑ j, LinearMap.single A S j (oneS j) := funext fun k => by
              rw [Finset.sum_apply]; symm
              exact (Finset.sum_eq_single k
                (fun j _ hj => Pi.single_eq_of_ne (M := S) (Ne.symm hj) _)
                (fun h => absurd (Finset.mem_univ k) h)).trans (Pi.single_eq_same (M := S) k _)
            conv_lhs => rw [h1s]
            rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i
              (fun j _ hj => by
                let φ : S j →ₗ[A] S i := (LinearMap.proj i).comp (f.comp (LinearMap.single A S j))
                have _ : Subsingleton (S j →ₗ[A] S i) :=
                  Module.finrank_zero_iff.mp (by rw [hhom j i, if_neg hj])
                exact LinearMap.congr_fun (Subsingleton.elim φ 0) (oneS j))
              (fun h => absurd (Finset.mem_univ i) h)]
          have hsm1 : LinearMap.single A S i (g i) = g i 0 • LinearMap.single A S i (oneS i) :=
            funext fun k => by
              by_cases hki : k = i
              · subst hki; change Pi.single (M := S) k (g k) k =
                  g k 0 • Pi.single (M := S) k (oneS k) k
                rw [Pi.single_eq_same (M := S), Pi.single_eq_same (M := S)]; exact hgi
              · change Pi.single (M := S) i (g i) k =
                  g i 0 • Pi.single (M := S) i (oneS i) k
                rw [Pi.single_eq_of_ne (M := S) hki,
                  Pi.single_eq_of_ne (M := S) hki, smul_zero]
          change f (LinearMap.single A S i (g i)) i 0 = f oneS i 0 * g i 0
          rw [h1, hsm1, LinearMap.map_smul_of_tower]; exact mul_comm (g i 0) _
        conv_lhs => rw [hg, map_sum, Finset.sum_apply,
          Finset.sum_eq_single i (fun j _ hj => hoff j hj)
            (fun h => absurd (Finset.mem_univ i) h)]
        rw [hlin, LinearMap.sum_apply, Finset.sum_apply]
        change f (fun _ _ => 1) i 0 * g i 0 =
          (∑ j : Fin e, ((f (fun _ _ => 1) j 0 • idem j) g i)) 0
        rw [Finset.sum_eq_single i (fun j _ hj => by
            change f (fun _ _ => 1) j 0 • Pi.single (M := S) j (g j) i = 0
            rw [Pi.single_eq_of_ne (M := S) (Ne.symm hj), smul_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        change f (fun _ _ => 1) i 0 * g i 0 =
          f (fun _ _ => 1) i 0 * (Pi.single (M := S) i (g i) i : Fin 1 → K) 0
        rw [Pi.single_eq_same (M := S)]
      refine hasFiniteGlobalDim_of_splitSemiprimary (K := K) (R := Λ) idem hidem horth hsum1
        ⊥ (fun x hx y => by rw [(Submodule.mem_bot _).mp hx]; simp)
        ⟨1, fun fn hfn => by
          rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
          exact (Submodule.mem_bot _).mp (hfn 0)⟩
        (fun f => ⟨fun i => f (fun _ _ => 1) i 0, by
          rw [Submodule.mem_bot, sub_eq_zero]; exact hdiag f⟩)
        (fun i => leftProjIdeal Λ (idem i))
        (fun i =>
          let oneB : B := fun _ _ => 1
          ⟨⟨idem i, ⟨1, one_mul _⟩⟩,
          fun h0 => by
            have := congrFun (congrFun (LinearMap.congr_fun (congrArg Subtype.val h0)
              oneB) i) 0
            have h1 : (Pi.single (M := S) i (fun _ : Fin 1 => (1 : K)) i : S i) =
                (fun _ => 1) := Pi.single_eq_same (M := S) i _
            exact one_ne_zero ((congrFun h1 0).symm.trans this),
          Subtype.ext (hidem i),
          fun x hx => by rw [(Submodule.mem_bot _).mp hx, zero_smul],
          fun w => ⟨w.1 oneB i 0, Subtype.ext (by
            rcases w.2 with ⟨u, hu⟩; rw [← hu]
            change u * idem i = algebraMap K Λ ((u * idem i) oneB i 0) * idem i
            conv_lhs => rw [hdiag u]
            rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => by
                rw [smul_mul_assoc, horth j i hj, smul_zero])
              (fun h => absurd (Finset.mem_univ i) h), smul_mul_assoc, hidem i,
              Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, one_mul]
            congr 1
            have : (u * idem i) oneB i 0 = u oneB i 0 := by
              conv_lhs => rw [hdiag u]
              rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => by
                rw [smul_mul_assoc, horth j i hj, smul_zero])
                (fun h => absurd (Finset.mem_univ i) h), smul_mul_assoc, hidem i]
              have h1 : (Pi.single (M := S) i (fun _ : Fin 1 => (1 : K)) i : S i) =
                  (fun _ => 1) := Pi.single_eq_same (M := S) i _
              change u oneB i 0 *
                (Pi.single (M := S) i (fun _ : Fin 1 => (1 : K)) i : S i) 0 = u oneB i 0
              rw [h1, mul_one]
            exact this.symm)⟩⟩)
        (fun i => ⟨0, leftProjIdeal_projective (hidem i)⟩)
    have hgdM : HasFiniteGlobalDim (Module.End A M) :=
      (hasFiniteGlobalDim_end_of_decomp S is hsurj eM').mpr hgdB
    exact ⟨hgdM, hcd⟩
  exact ⟨fun M _ _ _ _ _ => ⟨fun ⟨hf, _⟩ => ⟨hf, (hall M hf).2⟩,
      fun ⟨hf, _⟩ => ⟨hf, (hall M hf).1⟩⟩,
    fun M _ _ _ _ _ => ⟨fun ⟨hf, _⟩ => ⟨hf, Or.inl (hall M hf).2⟩,
      fun ⟨hf, _⟩ => ⟨hf, (hall M hf).1⟩⟩⟩

end Mathoverflow345357
