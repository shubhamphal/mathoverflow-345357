module

public import Mathoverflow345357.StableTubeClassification

/-!
# Brauer tree algebras: Frobenius structure, Green walk, and canonical strings

Supporting module for `Mathoverflow345357` (MathOverflow 345357, asked by Mare on
November 6, 2019). Develops symmetric-Frobenius Heller-Auslander-Reiten theory and the
finite-type Auslander completeness theorem (Section 7A), the Green walk single-cycle
theorem, explicit basis, symmetric Frobenius trace, and Cartan determinant of
`BrauerTreeAlgebra K T` (Section 7B), and canonical string modules (Section 7C).
-/

@[expose] public section

namespace Mathoverflow345357

universe u

/-! ## Section 7: Universal Brauer Tree Algebra Theory and Negative Resolution of Question 2

For every Brauer tree `T : BrauerTree` (arbitrary finite tree shape with `e = T.numEdges ≥ 1` edges,
arbitrary ribbon cyclic orderings, arbitrary exceptional vertex `T.vStar`, and arbitrary
multiplicity `m = T.mult ≥ 1`) and every field `K` (of arbitrary characteristic, without algebraic
closure), we construct the complete explicit basis and symmetric nondegenerate Frobenius form on
`BrauerTreeAlgebra K T`, prove `Module.finrank K (BrauerTreeAlgebra K T) = ∑ v, m_v * deg(v)^2` and
`det C_{B_K(T)} = m * e + 1`, classify all finite-dimensional indecomposable left `B_K(T)`-modules
via canonical bipartite-oriented strings and symmetric-Frobenius Heller-Auslander-Reiten theory,
prove `det C_{Aus(B_K(T))} = 1`,
  and instantiate `SplitStableTube K (BrauerTreeAlgebra K T) e (m*e)`.
-/

/-! ### Section 7A: Symmetric-Frobenius Heller-Auslander-Reiten & Auslander completeness theorem -/

/-- Universal Heller-Auslander-Reiten theorem for a finite-dimensional symmetric `K`-algebra `B`
with symmetric nondegenerate Frobenius linear form `tr : B →ₗ[K] K`: given an exact two-step
projective resolution `0 → U → Q₀ → Q₁ → V → 0` (with `Q₀ = ∀ a, leftProjIdeal B (e₀ a)` and
`Q₁ = ∀ c, leftProjIdeal B (e₁ c)` for idempotents `e₀, e₁`) and a non-split short exact sequence
`0 → U → M → V → 0` such that `End_B(V)` is a local ring and every non-unit `ψ ∈ End_B(U)` factors
through `ι : U → M`, `ι` is left-almost-split and `π` is right-almost-split among ALL
finite-dimensional left `B`-modules `Y`. -/
lemma symmetric_heller_almostSplit {K B : Type u} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B]
    (tr : B →ₗ[K] K) (htr_sym : ∀ a b : B, tr (a * b) = tr (b * a))
    (htr_nd : ∀ a : B, a ≠ 0 → ∃ b : B, tr (a * b) ≠ 0)
    {k₀ k₁ : ℕ} (e₀ : Fin k₀ → B) (he₀ : ∀ a, e₀ a * e₀ a = e₀ a)
    (e₁ : Fin k₁ → B) (he₁ : ∀ c, e₁ c * e₁ c = e₁ c)
    {U V M : Type u} [AddCommGroup U] [Module K U] [Module B U] [IsScalarTower K B U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
    [FiniteDimensional K V] [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
    [FiniteDimensional K M]
    (hVloc : IsLocalRing (Module.End B V))
    (j₀ : U →ₗ[B] ∀ a : Fin k₀, leftProjIdeal B (e₀ a))
    (q : (∀ a : Fin k₀, leftProjIdeal B (e₀ a)) →ₗ[B] ∀ c : Fin k₁, leftProjIdeal B (e₁ c))
    (p : (∀ c : Fin k₁, leftProjIdeal B (e₁ c)) →ₗ[B] V)
    (hp_surj : Function.Surjective p)
    (hker_p : LinearMap.ker p = LinearMap.range q)
    (hj₀_inj : Function.Injective j₀)
    (hker_q : LinearMap.ker q = LinearMap.range j₀)
    (ι : U →ₗ[B] M) (π : M →ₗ[B] V)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hker_π : LinearMap.ker π = LinearMap.range ι)
    (hnonsplit : ¬ ∃ s : V →ₗ[B] M, π.comp s = LinearMap.id)
    (hrad_fac : ∀ ψ : Module.End B U, ¬ IsUnit ψ → ∃ f : M →ₗ[B] U, f.comp ι = ψ) :
    (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
        [FiniteDimensional K Y] (g : U →ₗ[B] Y),
        (¬ ∃ r : Y →ₗ[B] U, r.comp g = LinearMap.id) →
        ∃ f : M →ₗ[B] Y, f.comp ι = g) ∧
    (∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
        [FiniteDimensional K Y] (g : Y →ₗ[B] V),
        (¬ ∃ s : V →ₗ[B] Y, g.comp s = LinearMap.id) →
        ∃ f : Y →ₗ[B] M, π.comp f = g) := by
  let Q₀ := ∀ a : Fin k₀, leftProjIdeal B (e₀ a)
  let Q₁ := ∀ c : Fin k₁, leftProjIdeal B (e₁ c)
  have hmem₀ : ∀ a, e₀ a ∈ leftProjIdeal B (e₀ a) :=
    fun a => (mem_leftProjIdeal_of_idem (he₀ a) _).mpr (he₀ a)
  have hmem₁ : ∀ c, e₁ c ∈ leftProjIdeal B (e₁ c) :=
    fun c => (mem_leftProjIdeal_of_idem (he₁ c) _).mpr (he₁ c)
  let g₀ : ∀ a : Fin k₀, Q₀ := fun a => Pi.single a ⟨e₀ a, hmem₀ a⟩
  let g₁ : ∀ c : Fin k₁, Q₁ := fun c => Pi.single c ⟨e₁ c, hmem₁ c⟩
  have hQ₁_sum : ∀ z : Q₁, (∑ c : Fin k₁, (z c).1 • g₁ c) = z := fun z => by
    funext c; apply Subtype.ext
    rw [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single c
      (fun c' _ hc => by
        change (z c').1 * (g₁ c' c).1 = 0
        have : (g₁ c' c).1 = 0 := by simp [g₁, Pi.single_eq_of_ne (Ne.symm hc)]
        rw [this, mul_zero])
      (fun h => absurd (Finset.mem_univ c) h)]
    change (z c).1 * (g₁ c c).1 = (z c).1
    have : (g₁ c c).1 = e₁ c := by simp [g₁]
    rw [this]; exact (mem_leftProjIdeal_of_idem (he₁ c) (z c).1).mp (z c).2
  have hQ₀_sum : ∀ w : Q₀, (∑ a : Fin k₀, (w a).1 • g₀ a) = w := fun w => by
    funext a; apply Subtype.ext
    rw [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single a
      (fun a' _ ha => by
        change (w a').1 * (g₀ a' a).1 = 0
        have : (g₀ a' a).1 = 0 := by simp [g₀, Pi.single_eq_of_ne (Ne.symm ha)]
        rw [this, mul_zero])
      (fun h => absurd (Finset.mem_univ a) h)]
    change (w a).1 * (g₀ a a).1 = (w a).1
    have : (g₀ a a).1 = e₀ a := by simp [g₀]
    rw [this]; exact (mem_leftProjIdeal_of_idem (he₀ a) (w a).1).mp (w a).2
  choose mc hmc using fun c : Fin k₁ => hπ_surj (p (g₁ c))
  let σ₀ : Q₁ →ₗ[B] M :=
    { toFun := fun z => ∑ c : Fin k₁, (z c).1 • mc c
      map_add' := fun z₁ z₂ => by
        change (∑ c, ((z₁ c).1 + (z₂ c).1) • mc c) = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun b z => by
        change (∑ c, (b * (z c).1) • mc c) = _
        simp only [mul_smul, ← Finset.smul_sum]; rfl }
  have hπσ : ∀ z : Q₁, π (σ₀ z) = p z := fun z => by
    change π (∑ c, (z c).1 • mc c) = p z
    conv_rhs => rw [← hQ₁_sum z]
    simp only [map_sum, map_smul, hmc]
  have hσq : ∀ w : Q₀, ∃ u : U, ι u = σ₀ (q w) := fun w =>
    LinearMap.mem_range.mp (hker_π ▸ LinearMap.mem_ker.mpr (by
      rw [hπσ]; exact LinearMap.mem_ker.mp (hker_p.symm ▸ LinearMap.mem_range_self q w)))
  let τ₀ : Q₀ →ₗ[B] U :=
    { toFun := fun w => (hσq w).choose
      map_add' := fun w₁ w₂ => hι_inj (by
        change ι (hσq (w₁ + w₂)).choose = ι ((hσq w₁).choose + (hσq w₂).choose)
        rw [(hσq (w₁ + w₂)).choose_spec, ι.map_add, (hσq w₁).choose_spec, (hσq w₂).choose_spec,
          q.map_add, σ₀.map_add])
      map_smul' := fun b w => hι_inj (by
        change ι (hσq (b • w)).choose = ι (b • (hσq w).choose)
        rw [(hσq (b • w)).choose_spec, LinearMap.map_smul ι, (hσq w).choose_spec,
          LinearMap.map_smul q, LinearMap.map_smul σ₀]) }
  have hιτ : ∀ w : Q₀, ι (τ₀ w) = σ₀ (q w) := fun w => (hσq w).choose_spec
  -- Extension criterion: `g : U → Y` factors through `ι` iff `g ∘ τ₀` factors through `q`.
  have hfac_iff : ∀ {Y : Type u} [AddCommGroup Y] [Module B Y] (g : U →ₗ[B] Y),
      (∃ f : M →ₗ[B] Y, f.comp ι = g) ↔ (∃ δ : Q₁ →ₗ[B] Y, δ.comp q = g.comp τ₀) := by
    intro Y _ _ g; refine ⟨fun ⟨f, hf⟩ => ⟨f.comp σ₀, LinearMap.ext fun w => by
      change f (σ₀ (q w)) = g (τ₀ w); rw [← hιτ, ← LinearMap.comp_apply, hf]⟩,
      fun ⟨δ, hδ⟩ => ?_⟩
    have hlz : ∀ m : M, ∃ z : Q₁, p z = π m := fun m => hp_surj (π m)
    have hlu : ∀ (m : M) (z : Q₁), p z = π m → ∃ u : U, ι u = m - σ₀ z := fun m z hz =>
      LinearMap.mem_range.mp
      (hker_π ▸ LinearMap.mem_ker.mpr (show π (m - σ₀ z) = 0 by rw [map_sub, hπσ, hz, sub_self]))
    have hwd : ∀ (m : M) (z₁ z₂ : Q₁) (u₁ u₂ : U), p z₁ = π m → p z₂ = π m →
        ι u₁ = m - σ₀ z₁ → ι u₂ = m - σ₀ z₂ → g u₁ + δ z₁ = g u₂ + δ z₂ := by
      intro m z₁ z₂ u₁ u₂ hz₁ hz₂ hu₁ hu₂
      have hzp : z₁ - z₂ ∈ LinearMap.ker p := by change p (z₁ - z₂) = 0; rw [map_sub, hz₁, hz₂,
        sub_self]
      rw [hker_p] at hzp; rcases hzp with ⟨w, hw⟩
      have hue : u₁ - u₂ = -τ₀ w := hι_inj (by
        rw [map_sub, map_neg, hιτ, hw, hu₁, hu₂, map_sub]; abel)
      have hgw : g (u₁ - u₂) + δ (z₁ - z₂) = 0 := by
        rw [hue, map_neg, ← hw, show δ (q w) = g (τ₀ w) from LinearMap.congr_fun hδ w]
        exact neg_add_cancel _
      rw [map_sub, map_sub] at hgw; exact eq_of_sub_eq_zero (by abel_nf at hgw ⊢; exact hgw)
    let mkF : M → Y := fun m =>
      let z := (hlz m).choose
      g (hlu m z (hlz m).choose_spec).choose + δ z
    refine ⟨{ toFun := mkF
              map_add' := fun m₁ m₂ => by
                let z₁ := (hlz m₁).choose; let z₂ := (hlz m₂).choose
                let z₁₂ := (hlz (m₁ + m₂)).choose
                let u₁ := (hlu m₁ z₁ (hlz m₁).choose_spec).choose
                let u₂ := (hlu m₂ z₂ (hlz m₂).choose_spec).choose
                let u₁₂ := (hlu (m₁ + m₂) z₁₂ (hlz (m₁ + m₂)).choose_spec).choose
                have heq := hwd (m₁ + m₂) z₁₂ (z₁ + z₂) u₁₂ (u₁ + u₂)
                  (hlz (m₁ + m₂)).choose_spec
                  (by rw [map_add, (hlz m₁).choose_spec, (hlz m₂).choose_spec, map_add])
                  (hlu (m₁ + m₂) z₁₂ (hlz (m₁ + m₂)).choose_spec).choose_spec
                  (by rw [ι.map_add, (hlu m₁ z₁ (hlz m₁).choose_spec).choose_spec,
                      (hlu m₂ z₂ (hlz m₂).choose_spec).choose_spec, σ₀.map_add]; abel)
                dsimp only [mkF]; exact heq.trans (by rw [g.map_add, δ.map_add]; abel)
              map_smul' := fun b m => by
                let z := (hlz m).choose; let zb := (hlz (b • m)).choose
                let u := (hlu m z (hlz m).choose_spec).choose
                let ub := (hlu (b • m) zb (hlz (b • m)).choose_spec).choose
                have heq := hwd (b • m) zb (b • z) ub (b • u) (hlz (b • m)).choose_spec
                  (by rw [map_smul, (hlz m).choose_spec, map_smul])
                  (hlu (b • m) zb (hlz (b • m)).choose_spec).choose_spec
                  (by rw [ι.map_smul, (hlu m z (hlz m).choose_spec).choose_spec,
                      σ₀.map_smul, smul_sub])
                dsimp only [mkF]; exact heq.trans (by rw [g.map_smul, δ.map_smul, smul_add]; rfl) },
      LinearMap.ext fun u => by
        let z := (hlz (ι u)).choose
        let u' := (hlu (ι u) z (hlz (ι u)).choose_spec).choose
        have h0 : π (ι u) = 0 :=
          LinearMap.mem_ker.mp (hker_π.symm ▸ LinearMap.mem_range.mpr ⟨u, rfl⟩)
        have heq := hwd (ι u) z 0 u' u (hlz (ι u)).choose_spec (by rw [map_zero, h0])
          (hlu (ι u) z (hlz (ι u)).choose_spec).choose_spec (by rw [map_zero, sub_zero])
        change mkF (ι u) = g u; dsimp only [mkF]
        exact heq.trans (by rw [map_zero, add_zero])⟩
  -- Co-induced `B`-linear map `coind λ : Y →ₗ[B] B` with `tr (coind λ y) = λ y` via `tr`.
  let trBil : B →ₗ[K] Module.Dual K B :=
    { toFun := fun b =>
        { toFun := fun a => tr (a * b)
          map_add' := fun a₁ a₂ => by rw [add_mul, map_add]
          map_smul' := fun c a => by
            rw [Algebra.smul_mul_assoc, map_smul]; rfl }
      map_add' := fun b₁ b₂ => LinearMap.ext fun a => by
        change tr (a * (b₁ + b₂)) = _; rw [mul_add, map_add]; rfl
      map_smul' := fun c b => LinearMap.ext fun a => by
        change tr (a * (c • b)) = _; rw [Algebra.mul_smul_comm, map_smul]; rfl }
  have htrBil_inj : Function.Injective trBil := fun b₁ b₂ h => by
    by_contra hne
    rcases htr_nd (b₁ - b₂) (sub_ne_zero.mpr hne) with ⟨a, ha⟩
    rw [htr_sym] at ha
    exact ha (by
      have := LinearMap.congr_fun (show trBil (b₁ - b₂) = 0 by rw [map_sub, h, sub_self]) a
      exact this)
  have htrBil_bij : Function.Bijective trBil :=
    ⟨htrBil_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp htrBil_inj⟩
  let trEq : B ≃ₗ[K] Module.Dual K B := LinearEquiv.ofBijective trBil htrBil_bij
  have hcoind : ∀ {Y : Type u} [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
      (lam : Y →ₗ[K] K) (e : B) (he : e * e = e),
      ∃ φ : Y →ₗ[B] leftProjIdeal B e, ∀ y : Y, tr (φ (e • y)).1 = lam (e • y) := by
    intro Y _ _ _ _ lam e he
    let φ₀ : Y → B := fun y => trEq.symm
      { toFun := fun a => lam (a • y)
        map_add' := fun a₁ a₂ => by rw [add_smul, map_add]
        map_smul' := fun c a => by
          change lam ((c • a) • y) = c • lam (a • y)
          rw [smul_assoc, map_smul] }
    have hφ₀_spec : ∀ (y : Y) (a : B), tr (a * φ₀ y) = lam (a • y) := fun y a =>
      LinearMap.congr_fun (trEq.apply_symm_apply _) a
    have hφ₀_smul : ∀ (b : B) (y : Y), φ₀ (b • y) = b * φ₀ y := fun b y =>
      trEq.injective (LinearMap.ext fun a => by
        change tr (a * φ₀ (b • y)) = tr (a * (b * φ₀ y))
        rw [← mul_assoc, hφ₀_spec, hφ₀_spec, mul_smul])
    refine ⟨{ toFun := fun y => ⟨φ₀ y * e, (mem_leftProjIdeal_of_idem he _).mpr
                (by rw [mul_assoc, he])⟩
              map_add' := fun y₁ y₂ => Subtype.ext (by
                change φ₀ (y₁ + y₂) * e = φ₀ y₁ * e + φ₀ y₂ * e
                rw [← add_mul]; congr 1
                exact trEq.injective (LinearMap.ext fun a => by
                  change tr (a * φ₀ (y₁ + y₂)) = tr (a * (φ₀ y₁ + φ₀ y₂))
                  rw [mul_add, map_add, hφ₀_spec, hφ₀_spec, hφ₀_spec, smul_add, map_add]))
              map_smul' := fun b y => Subtype.ext (by
                change φ₀ (b • y) * e = b * (φ₀ y * e); rw [hφ₀_smul, mul_assoc]) },
      fun y => by
        change tr (φ₀ (e • y) * e) = lam (e • y)
        rw [htr_sym, hφ₀_spec, ← mul_smul, he]⟩
  -- Symmetric nondegenerate pairing `pair Y α β = ∑ a, tr ((α (β (g₀ a)) a).1)` between
  -- `Hom_B(Y, Q₀)` and `Hom_B(Q₀, Y)`, adjoint to `q` and functorial in `Y`.
  have hleft : ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
      [FiniteDimensional K Y] (g : U →ₗ[B] Y),
      (¬ ∃ r : Y →ₗ[B] U, r.comp g = LinearMap.id) →
      ∃ f : M →ₗ[B] Y, f.comp ι = g := by
    intro Y _ _ _ _ _ g hns
    rw [hfac_iff]
    let pair : ∀ {Z : Type u} [AddCommGroup Z] [Module B Z],
        (Z →ₗ[B] Q₀) → (Q₀ →ₗ[B] Z) → K :=
      fun α β => ∑ a : Fin k₀, tr (α (β (g₀ a)) a).1
    have hpair_adj : ∀ {Z : Type u} [AddCommGroup Z] [Module B Z]
        (α : Z →ₗ[B] Q₀) (δ : Q₁ →ₗ[B] Z),
        pair α (δ.comp q) = ∑ c : Fin k₁, tr (q (α (δ (g₁ c))) c).1 := by
      intro Z _ _ α δ
      have hstep : ∀ a : Fin k₀,
          tr (α (δ (q (g₀ a))) a).1 =
            ∑ c : Fin k₁, tr ((α (δ (g₁ c)) a).1 * (q (g₀ a) c).1) := fun a => by
        conv_lhs => rw [← hQ₁_sum (q (g₀ a)), map_sum, map_sum]
        rw [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, map_smul, Pi.smul_apply, SetLike.val_smul, smul_eq_mul, htr_sym]
      simp_rw [pair, LinearMap.comp_apply, hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hqa : ∀ w : Q₀, (q w c).1 = ∑ a : Fin k₀, (w a).1 * (q (g₀ a) c).1 := fun w => by
        conv_lhs => rw [← hQ₀_sum w, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, SetLike.val_smul,
          AddSubmonoidClass.coe_finsetSum, smul_eq_mul]
      rw [hqa, map_sum]
    have hnd_L : ∀ (α : Y →ₗ[B] Q₀), (∀ β : Q₀ →ₗ[B] Y, pair α β = 0) → α = 0 := by
      intro α h0; by_contra hne
      have hex : ∃ (y : Y) (a : Fin k₀), (α y a).1 ≠ 0 := by
        by_contra hall; exact hne (LinearMap.ext fun y => funext fun a => Subtype.ext
          (by by_contra ha; exact hall ⟨y, a, ha⟩))
      rcases hex with ⟨y, a₀, ha₀⟩
      rcases htr_nd (α y a₀).1 ha₀ with ⟨b, hb⟩
      let β : Q₀ →ₗ[B] Y :=
        { toFun := fun w => (w a₀).1 • (b • y)
          map_add' := fun w₁ w₂ => by
            change ((w₁ a₀).1 + (w₂ a₀).1) • _ = _; rw [add_smul]
          map_smul' := fun r w => by
            change (r * (w a₀).1) • _ = _; rw [mul_smul]; rfl }
      have hp := h0 β
      dsimp only [pair, β, LinearMap.coe_mk, AddHom.coe_mk] at hp
      rw [Finset.sum_eq_single a₀
        (fun a _ ha => by
          have : (g₀ a a₀).1 = 0 := by simp [g₀, Pi.single_eq_of_ne (Ne.symm ha)]
          rw [this, zero_smul, map_zero]; exact map_zero tr)
        (fun h => absurd (Finset.mem_univ a₀) h)] at hp
      have hga : (g₀ a₀ a₀).1 = e₀ a₀ := by simp [g₀]
      rw [hga, map_smul, map_smul] at hp
      change tr (e₀ a₀ * (b * (α y a₀).1)) = 0 at hp
      rw [← mul_assoc, htr_sym, ← mul_assoc,
        (mem_leftProjIdeal_of_idem (he₀ a₀) (α y a₀).1).mp (α y a₀).2] at hp
      exact hb hp
    have hnd_R : ∀ (β : Q₀ →ₗ[B] Y), (∀ α : Y →ₗ[B] Q₀, pair α β = 0) → β = 0 := by
      intro β h0; by_contra hne
      have hex : ∃ a : Fin k₀, β (g₀ a) ≠ 0 := by
        by_contra hall; exact hne (LinearMap.ext fun w => by
          rw [← hQ₀_sum w, map_sum]
          exact Finset.sum_eq_zero fun a _ => by
            rw [map_smul, show β (g₀ a) = 0 by by_contra h; exact hall ⟨a, h⟩, smul_zero])
      rcases hex with ⟨a₀, ha₀⟩
      have he_fix : e₀ a₀ • β (g₀ a₀) = β (g₀ a₀) := by
        rw [← map_smul]; refine congrArg β (funext fun a => Subtype.ext ?_)
        by_cases ha : a = a₀
        · subst ha; change e₀ a * (g₀ a a).1 = (g₀ a a).1
          have : (g₀ a a).1 = e₀ a := by simp [g₀]
          rw [this]; exact he₀ a
        · change e₀ a₀ * (g₀ a₀ a).1 = (g₀ a₀ a).1
          have : (g₀ a₀ a).1 = 0 := by
            rw [show g₀ a₀ a = 0 from Pi.single_eq_of_ne ha _]; rfl
          rw [this, mul_zero]
      -- Pick a `K`-linear functional `lam : Y →ₗ[K] K` with `lam (β (g₀ a₀)) ≠ 0`.
      have hex_lam : ∃ lam : Module.Dual K Y, lam (β (g₀ a₀)) ≠ 0 := by
        by_contra hno
        exact ha₀ ((Module.forall_dual_apply_eq_zero_iff K (β (g₀ a₀))).mp fun f =>
          Classical.byContradiction fun hf => hno ⟨f, hf⟩)
      rcases hex_lam with ⟨lam, hlam⟩
      rcases hcoind lam (e₀ a₀) (he₀ a₀) with ⟨φ, hφ⟩
      let α : Y →ₗ[B] Q₀ := (LinearMap.single B (fun a => leftProjIdeal B (e₀ a)) a₀).comp φ
      have hp := h0 α
      dsimp only [pair, α, LinearMap.comp_apply, LinearMap.single_apply] at hp
      rw [Finset.sum_eq_single a₀
        (fun a _ ha => by
          have : ((Pi.single a₀ (φ (β (g₀ a))) : Q₀) a).1 = 0 := by
            rw [Pi.single_eq_of_ne ha]; rfl
          rw [this, map_zero])
        (fun h => absurd (Finset.mem_univ a₀) h), Pi.single_eq_same, ← he_fix, hφ, he_fix] at hp
      exact hlam hp
    have hnd_Q₁ : ∀ (ξ : Y →ₗ[B] Q₁),
        (∀ δ : Q₁ →ₗ[B] Y, ∑ c : Fin k₁, tr (ξ (δ (g₁ c)) c).1 = 0) → ξ = 0 := by
      intro ξ h0; by_contra hne
      have hex : ∃ (y : Y) (c : Fin k₁), (ξ y c).1 ≠ 0 := by
        by_contra hall; exact hne (LinearMap.ext fun y => funext fun c => Subtype.ext
          (by by_contra hc; exact hall ⟨y, c, hc⟩))
      rcases hex with ⟨y, c₀, hc₀⟩
      rcases htr_nd (ξ y c₀).1 hc₀ with ⟨b, hb⟩
      let δ : Q₁ →ₗ[B] Y :=
        { toFun := fun z => (z c₀).1 • (b • y)
          map_add' := fun z₁ z₂ => by change ((z₁ c₀).1 + (z₂ c₀).1) • _ = _; rw [add_smul]
          map_smul' := fun r z => by change (r * (z c₀).1) • _ = _; rw [mul_smul]; rfl }
      have hp := h0 δ
      rw [Finset.sum_eq_single c₀
        (fun c _ hc => by
          have : (g₁ c c₀).1 = 0 := by simp [g₁, Pi.single_eq_of_ne (Ne.symm hc)]
          change tr (ξ ((g₁ c c₀).1 • (b • y)) c).1 = 0
          rw [this, zero_smul, map_zero]; exact map_zero tr)
        (fun h => absurd (Finset.mem_univ c₀) h)] at hp
      have hgc : (g₁ c₀ c₀).1 = e₁ c₀ := by simp [g₁]
      change tr (ξ ((g₁ c₀ c₀).1 • (b • y)) c₀).1 = 0 at hp
      rw [hgc, ξ.map_smul, ξ.map_smul] at hp
      change tr (e₁ c₀ * (b * (ξ y c₀).1)) = 0 at hp
      rw [← mul_assoc, htr_sym, ← mul_assoc,
        (mem_leftProjIdeal_of_idem (he₁ c₀) (ξ y c₀).1).mp (ξ y c₀).2] at hp
      exact hb hp
    -- Finite-dimensional orthogonal complement duality `W₁^⊥ = W₂ ⇒ W₂^⊥ = W₁`.
    have _ : FiniteDimensional K Q₀ := inferInstance
    let H₁ := Y →ₗ[B] Q₀
    let H₂ := Q₀ →ₗ[B] Y
    have _ : FiniteDimensional K H₁ := FiniteDimensional.of_injective
      ({ toFun := fun f => f.restrictScalars K, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : H₁ →ₗ[K] (Y →ₗ[K] Q₀))
      fun _ _ h => LinearMap.ext fun z => LinearMap.congr_fun h z
    have _ : FiniteDimensional K H₂ := FiniteDimensional.of_injective
      ({ toFun := fun f => f.restrictScalars K, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : H₂ →ₗ[K] (Q₀ →ₗ[K] Y))
      fun _ _ h => LinearMap.ext fun z => LinearMap.congr_fun h z
    let pBil : H₂ →ₗ[K] Module.Dual K H₁ :=
      { toFun := fun β =>
          { toFun := fun α => pair α β
            map_add' := fun α₁ α₂ => by
              change (∑ a, tr ((α₁ (β (g₀ a)) a).1 + (α₂ (β (g₀ a)) a).1)) =
                (∑ a, tr (α₁ (β (g₀ a)) a).1) + ∑ a, tr (α₂ (β (g₀ a)) a).1
              simp only [tr.map_add, Finset.sum_add_distrib]
            map_smul' := fun c α => by
              have : ∀ a, ((c • α) (β (g₀ a)) a).1 = c • (α (β (g₀ a)) a).1 := fun _ => rfl
              change (∑ a, tr (((c • α) (β (g₀ a)) a).1)) = c * ∑ a, tr (α (β (g₀ a)) a).1
              simp only [this, map_smul, smul_eq_mul, ← Finset.mul_sum] }
        map_add' := fun β₁ β₂ => LinearMap.ext fun α => by
          have : ∀ a, (α (β₁ (g₀ a) + β₂ (g₀ a)) a).1 =
              (α (β₁ (g₀ a)) a).1 + (α (β₂ (g₀ a)) a).1 := fun a => by rw [α.map_add]; rfl
          change (∑ a, tr (α (β₁ (g₀ a) + β₂ (g₀ a)) a).1) =
            (∑ a, tr (α (β₁ (g₀ a)) a).1) + ∑ a, tr (α (β₂ (g₀ a)) a).1
          simp only [this, tr.map_add, Finset.sum_add_distrib]
        map_smul' := fun c β => LinearMap.ext fun α => by
          change (∑ a, tr (α (c • β (g₀ a)) a).1) = c * ∑ a, tr (α (β (g₀ a)) a).1
          have : ∀ a, (α (c • β (g₀ a)) a).1 = c • (α (β (g₀ a)) a).1 := fun a => by
            rw [← algebraMap_smul B c, map_smul, algebraMap_smul]; rfl
          simp only [this, map_smul, smul_eq_mul, ← Finset.mul_sum] }
    let qBil : H₁ →ₗ[K] Module.Dual K H₂ :=
      { toFun := fun α =>
          { toFun := fun β => pair α β
            map_add' := fun β₁ β₂ => LinearMap.congr_fun (pBil.map_add β₁ β₂) α
            map_smul' := fun c β => LinearMap.congr_fun (pBil.map_smul c β) α }
        map_add' := fun α₁ α₂ => LinearMap.ext fun β => (pBil β).map_add α₁ α₂
        map_smul' := fun c α => LinearMap.ext fun β => (pBil β).map_smul c α }
    have hpBil_inj : Function.Injective pBil := fun β₁ β₂ h => sub_eq_zero.mp
      (hnd_R (β₁ - β₂) fun α =>
        LinearMap.congr_fun (show pBil (β₁ - β₂) = 0 by rw [map_sub, h, sub_self]) α)
    have hqBil_inj : Function.Injective qBil := fun α₁ α₂ h => sub_eq_zero.mp
      (hnd_L (α₁ - α₂) fun β =>
        LinearMap.congr_fun (show qBil (α₁ - α₂) = 0 by rw [map_sub, h, sub_self]) β)
    have hdim_eq : Module.finrank K H₁ = Module.finrank K H₂ := le_antisymm
      ((LinearMap.finrank_le_finrank_of_injective hqBil_inj).trans Subspace.dual_finrank_eq.le)
      ((LinearMap.finrank_le_finrank_of_injective hpBil_inj).trans Subspace.dual_finrank_eq.le)
    let W₁ : Submodule K H₂ :=
      { carrier := {β | ∃ δ : Q₁ →ₗ[B] Y, δ.comp q = β}
        zero_mem' := ⟨0, LinearMap.zero_comp q⟩
        add_mem' := fun ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩ => ⟨δ₁ + δ₂, by rw [LinearMap.add_comp, h₁, h₂]⟩
        smul_mem' := fun c _ ⟨δ, h⟩ => ⟨c • δ, LinearMap.ext fun w => by
          rw [← h]; rfl⟩ }
    let W₂ : Submodule K H₁ :=
      { carrier := {α | q.comp α = 0}
        zero_mem' := LinearMap.comp_zero q
        add_mem' := fun h₁ h₂ => by change q.comp _ = 0; rw [LinearMap.comp_add, h₁, h₂, add_zero]
        smul_mem' := fun c α h => LinearMap.ext fun y => by
          change q (c • α y) = 0
          rw [← algebraMap_smul B c, map_smul, algebraMap_smul,
            show q (α y) = 0 from LinearMap.congr_fun h y, smul_zero] }
    let resW₂ : H₂ →ₗ[K] Module.Dual K W₂ :=
      { toFun := fun β => (pBil β).comp W₂.subtype
        map_add' := fun β₁ β₂ => by rw [map_add]; rfl
        map_smul' := fun c β => by rw [map_smul]; rfl }
    have hW₁_le : W₁ ≤ LinearMap.ker resW₂ := fun β ⟨δ, hδ⟩ => LinearMap.ext fun ⟨α, hα⟩ => by
      subst hδ; change pair α (δ.comp q) = 0; rw [hpair_adj]
      have hqa : ∀ y, q (α y) = 0 := LinearMap.congr_fun hα
      exact Finset.sum_eq_zero fun c _ => by rw [hqa]; exact map_zero tr
    -- Also `ker (H₁ → Dual W₁) = W₂`, giving `finrank W₂ ≥ finrank H₁ - finrank W₁`, hence
    -- `finrank (ker resW₂) ≤ finrank H₂ - finrank W₂ ≤ finrank W₁` so `ker resW₂ = W₁`.
    let resW₁ : H₁ →ₗ[K] Module.Dual K W₁ :=
      { toFun := fun α => (qBil α).comp W₁.subtype
        map_add' := fun α₁ α₂ => by rw [map_add]; rfl
        map_smul' := fun c α => by rw [map_smul]; rfl }
    have hker₁ : LinearMap.ker resW₁ = W₂ := by
      ext α; refine ⟨fun hα => LinearMap.ext fun y => ?_, fun hα => LinearMap.ext fun ⟨β, hβ⟩ =>
        LinearMap.congr_fun (hW₁_le hβ) ⟨α, hα⟩⟩
      have hq0 : q.comp α = 0 := hnd_Q₁ (q.comp α) fun δ => by
        exact (hpair_adj α δ).symm.trans (LinearMap.congr_fun hα ⟨δ.comp q, ⟨δ, rfl⟩⟩)
      exact LinearMap.congr_fun hq0 y
    have hr1 := LinearMap.finrank_range_add_finrank_ker resW₁
    have hb1 : Module.finrank K (LinearMap.range resW₁) ≤ Module.finrank K W₁ :=
      (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le
    rw [hker₁] at hr1
    have hresW₂_surj : Function.Surjective resW₂ := by
      have hpBil_surj : Function.Surjective pBil :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (hdim_eq.symm.trans Subspace.dual_finrank_eq.symm)).mp hpBil_inj
      intro μ
      rcases W₂.subtype.exists_leftInverse_of_injective W₂.ker_subtype with ⟨ret, hret⟩
      rcases hpBil_surj (μ.comp ret) with ⟨β, hβ⟩
      exact ⟨β, LinearMap.ext fun w => by
        change pBil β w.1 = μ w; rw [hβ]; exact congrArg μ (LinearMap.congr_fun hret w)⟩
    have hr2 := LinearMap.finrank_range_add_finrank_ker resW₂
    rw [LinearMap.range_eq_top.mpr hresW₂_surj, finrank_top, Subspace.dual_finrank_eq] at hr2
    have hW₁_eq : W₁ = LinearMap.ker resW₂ :=
      Submodule.eq_of_le_of_finrank_eq hW₁_le (by
        have hle : Module.finrank K W₁ ≤ Module.finrank K (LinearMap.ker resW₂) :=
          Submodule.finrank_mono hW₁_le
        omega)
    -- Verify `g.comp τ₀ ∈ ker resW₂` via `hrad_fac`.
    change g.comp τ₀ ∈ W₁; rw [hW₁_eq]
    refine LinearMap.ext fun ⟨α, hα⟩ => ?_
    change pair α (g.comp τ₀) = 0
    have hα_im : ∀ y : Y, ∃ u : U, j₀ u = α y := fun y =>
      LinearMap.mem_range.mp (hker_q ▸ LinearMap.mem_ker.mpr (LinearMap.congr_fun hα y))
    let φ : Y →ₗ[B] U :=
      { toFun := fun y => (hα_im y).choose
        map_add' := fun y₁ y₂ => hj₀_inj (by
          rw [map_add j₀, (hα_im (y₁ + y₂)).choose_spec, (hα_im y₁).choose_spec,
            (hα_im y₂).choose_spec, map_add α])
        map_smul' := fun b y => hj₀_inj (by
          rw [j₀.map_smul, (hα_im (b • y)).choose_spec, (hα_im y).choose_spec,
            α.map_smul]; rfl) }
    have hφ : j₀.comp φ = α := LinearMap.ext fun y => (hα_im y).choose_spec
    have hnu : ¬ IsUnit (φ.comp g : Module.End B U) := fun ⟨u, hu⟩ =>
      hns ⟨u.inv.comp φ, LinearMap.ext fun x => by
        change u.inv ((φ.comp g) x) = x; rw [← hu]; exact LinearMap.congr_fun u.inv_val x⟩
    rcases (hfac_iff (φ.comp g)).mp (hrad_fac _ hnu) with ⟨δ₀, hδ₀⟩
    rw [← hφ]
    change pair j₀ ((φ.comp g).comp τ₀) = 0
    rw [← hδ₀, hpair_adj]
    have hqj : ∀ x, q (j₀ x) = 0 := fun x =>
      LinearMap.mem_ker.mp (hker_q.symm ▸ LinearMap.mem_range.mpr ⟨x, rfl⟩)
    simp [hqj]
  -- Dual right-almost-split property via pullback + locality of `End_B(V)`.
  refine ⟨hleft, fun Y _ _ _ _ _ g hns => ?_⟩
  let pbSub : Submodule B (M × Y) :=
    { carrier := {p | π p.1 = g p.2}
      zero_mem' := by simp
      add_mem' := fun {p₁ p₂} h₁ h₂ => by
        change π (p₁.1 + p₂.1) = g (p₁.2 + p₂.2); rw [map_add, map_add, h₁, h₂]
      smul_mem' := fun b p h => by
        change π (b • p.1) = g (b • p.2); rw [map_smul, map_smul, h] }
  let pbSubK : Submodule K (M × Y) := pbSub.restrictScalars K
  have _ : FiniteDimensional K pbSub :=
    show FiniteDimensional K pbSubK from inferInstance
  let ι' : U →ₗ[B] pbSub :=
    { toFun := fun u => ⟨(ι u, 0), by
        change π (ι u) = g 0; rw [map_zero]
        exact LinearMap.mem_ker.mp (hker_π.symm ▸ LinearMap.mem_range.mpr ⟨u, rfl⟩)⟩
      map_add' := fun u₁ u₂ => Subtype.ext (Prod.ext (map_add ι u₁ u₂) (add_zero 0).symm)
      map_smul' := fun b u => Subtype.ext (Prod.ext (map_smul ι b u) (smul_zero b).symm) }
  by_cases hsp : ∃ r : pbSub →ₗ[B] U, r.comp ι' = LinearMap.id
  · rcases hsp with ⟨r, hr⟩
    have hly : ∀ y : Y, ∃ m : M, π m = g y := fun y => hπ_surj (g y)
    have hwd : ∀ (y : Y) (m₁ m₂ : M) (h₁ : π m₁ = g y) (h₂ : π m₂ = g y),
        m₁ - ι (r ⟨(m₁, y), h₁⟩) = m₂ - ι (r ⟨(m₂, y), h₂⟩) := fun y m₁ m₂ h₁ h₂ => by
      have hm : m₁ - m₂ ∈ LinearMap.ker π := by
        change π (m₁ - m₂) = 0; rw [map_sub, h₁, h₂, sub_self]
      rw [hker_π] at hm; rcases hm with ⟨u, hu⟩
      have hsub : (⟨(m₁, y), h₁⟩ : pbSub) - ⟨(m₂, y), h₂⟩ = ι' u :=
        Subtype.ext (Prod.ext hu.symm (sub_self y))
      have hru : r ⟨(m₁, y), h₁⟩ - r ⟨(m₂, y), h₂⟩ = u := by
        rw [← map_sub, hsub]; exact LinearMap.congr_fun hr u
      have hiu : ι (r ⟨(m₁, y), h₁⟩) - ι (r ⟨(m₂, y), h₂⟩) = m₁ - m₂ := by
        rw [← map_sub, hru, hu]
      exact eq_of_sub_eq_zero (by
        have : m₁ - ι (r ⟨(m₁, y), h₁⟩) - (m₂ - ι (r ⟨(m₂, y), h₂⟩)) =
          (m₁ - m₂) - (ι (r ⟨(m₁, y), h₁⟩) - ι (r ⟨(m₂, y), h₂⟩)) := by abel
        rw [this, hiu, sub_self])
    refine ⟨{ toFun := fun y => (hly y).choose - ι (r ⟨((hly y).choose, y), (hly y).choose_spec⟩)
              map_add' := fun y₁ y₂ => by
                rw [hwd (y₁ + y₂) _ ((hly y₁).choose + (hly y₂).choose) _
                  (by rw [map_add, (hly y₁).choose_spec, (hly y₂).choose_spec, map_add])]
                have : (⟨((hly y₁).choose + (hly y₂).choose, y₁ + y₂), _⟩ : pbSub) =
                    ⟨((hly y₁).choose, y₁), (hly y₁).choose_spec⟩ +
                    ⟨((hly y₂).choose, y₂), (hly y₂).choose_spec⟩ := rfl
                rw [this, map_add, map_add]; abel
              map_smul' := fun b y => by
                rw [hwd (b • y) _ (b • (hly y).choose) _
                  (by rw [map_smul, (hly y).choose_spec, map_smul])]
                have : (⟨(b • (hly y).choose, b • y), _⟩ : pbSub) =
                    b • ⟨((hly y).choose, y), (hly y).choose_spec⟩ := rfl
                rw [this, map_smul, map_smul]; exact (smul_sub _ _ _).symm },
      LinearMap.ext fun y => by
        change π (_ - ι _) = g y
        rw [map_sub, (hly y).choose_spec, show π (ι _) = 0 from LinearMap.mem_ker.mp
          (hker_π.symm ▸ LinearMap.mem_range.mpr ⟨_, rfl⟩), sub_zero]⟩
  · exfalso
    rcases hleft pbSub ι' hsp with ⟨h, hh⟩
    let h₁ : M →ₗ[B] M := (LinearMap.fst B M Y).comp (pbSub.subtype.comp h)
    let h₂ : M →ₗ[B] Y := (LinearMap.snd B M Y).comp (pbSub.subtype.comp h)
    have hh₁ι : ∀ u, h₁ (ι u) = ι u := fun u =>
      congrArg (fun z : pbSub => z.1.1) (LinearMap.congr_fun hh u)
    have hh₂ι : ∀ u, h₂ (ι u) = 0 := fun u =>
      congrArg (fun z : pbSub => z.1.2) (LinearMap.congr_fun hh u)
    have hπh : ∀ m, π (h₁ m) = g (h₂ m) := fun m => (h m).2
    -- Descend `h₂` and `id - h₁` along `π : M → V` (since both vanish on `range ι = ker π`).
    have hdesc : ∀ {Z : Type u} [AddCommGroup Z] [Module B Z] (k : M →ₗ[B] Z),
        (∀ u, k (ι u) = 0) → ∃ k' : V →ₗ[B] Z, ∀ m, k' (π m) = k m := by
      intro Z _ _ k hk
      have hwd : ∀ m₁ m₂, π m₁ = π m₂ → k m₁ = k m₂ := fun m₁ m₂ he => by
        have hm : m₁ - m₂ ∈ LinearMap.ker π := by
          change π (m₁ - m₂) = 0; rw [map_sub, he, sub_self]
        rw [hker_π] at hm; rcases hm with ⟨u, hu⟩
        exact sub_eq_zero.mp (by rw [← map_sub, ← hu, hk])
      refine ⟨{ toFun := fun v => k (hπ_surj v).choose
                map_add' := fun v₁ v₂ => by
                  rw [← map_add k]; exact hwd _ _ (by
                    rw [map_add π, (hπ_surj (v₁ + v₂)).choose_spec, (hπ_surj v₁).choose_spec,
                      (hπ_surj v₂).choose_spec])
                map_smul' := fun b v => by
                  rw [← map_smul k]; exact hwd _ _ (by
                    rw [π.map_smul, (hπ_surj (b • v)).choose_spec,
                      (hπ_surj v).choose_spec]; rfl) },
        fun m => hwd _ _ (hπ_surj (π m)).choose_spec⟩
    rcases hdesc h₂ hh₂ι with ⟨σ, hσ⟩
    rcases hdesc (LinearMap.id - h₁) (fun u => by change ι u - h₁ (ι u) = 0; rw [hh₁ι, sub_self])
      with ⟨α, hα⟩
    have hnu : ¬ IsUnit (g.comp σ : Module.End B V) := fun ⟨u, hu⟩ =>
      hns ⟨σ.comp u.inv, LinearMap.ext fun v => by
        change (g.comp σ) (u.inv v) = v; rw [← hu]; exact LinearMap.congr_fun u.val_inv v⟩
    rcases @IsLocalRing.isUnit_or_isUnit_of_add_one _ _ hVloc (g.comp σ) (1 - g.comp σ)
      (add_sub_cancel _ _) with hu | ⟨u, hu⟩
    · exact hnu hu
    · refine hnonsplit ⟨α.comp u.inv, LinearMap.ext fun v => ?_⟩
      have hπα : ∀ v', π (α v') = u.val v' := fun v' => by
        rcases hπ_surj v' with ⟨m, rfl⟩
        rw [hα, hu]; change π (m - h₁ m) = π m - g (σ (π m))
        rw [map_sub, hπh, hσ]
      change π (α (u.inv v)) = v; rw [hπα]; exact LinearMap.congr_fun u.val_inv v

/-- Auslander's finite-component completeness theorem (via Harada-Sai radical nilpotency
`basicEnd_radical_nilpotent`): if a finite family `obj : Fin r → Type u` of pairwise non-isomorphic
finite-dimensional split-local `B`-modules is closed under radical left-almost-split approximations
(for every `i : Fin r`, every `Y`, and every non-split-mono `g : obj i →ₗ[B] Y`, `g = ∑_t f_t ∘ ι_t`
along non-isomorphisms `ι_t : obj i →ₗ[B] obj (mid t)`) and every nonzero f.d. `B`-module `Y`
receives a nonzero `B`-linear map from some `obj i`, then every f.d. `B`-module `M` decomposes as a
finite direct sum `∀ a : Fin N, obj (idx a)`. -/
lemma auslander_component_decomp {K B : Type u} [Field K] [Ring B] [Algebra K B]
    {r : ℕ} (obj : Fin r → Type u)
    [∀ i, AddCommGroup (obj i)] [∀ i, Module K (obj i)] [∀ i, Module B (obj i)]
    [∀ i, IsScalarTower K B (obj i)] [∀ i, FiniteDimensional K (obj i)]
    (hsp : ∀ i, IsSplitLocalAlg K (Module.End B (obj i)))
    (hni : ∀ i j, Nonempty (obj i ≃ₗ[B] obj j) → i = j)
    (hpos : ∀ i, 0 < Module.finrank K (obj i))
    (hnz : ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
      [FiniteDimensional K Y], 0 < Module.finrank K Y → ∃ (i : Fin r) (g : obj i →ₗ[B] Y), g ≠ 0)
    (hlas : ∀ i : Fin r, ∃ (m : ℕ) (mid : Fin m → Fin r) (ι : ∀ t : Fin m, obj i →ₗ[B] obj (mid t)),
      (∀ t, i ≠ mid t) ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y]
        [FiniteDimensional K Y] (g : obj i →ₗ[B] Y),
        (¬ ∃ ret : Y →ₗ[B] obj i, ret.comp g = LinearMap.id) →
        ∃ f : ∀ t : Fin m, obj (mid t) →ₗ[B] Y, ∀ x, ∑ t : Fin m, f t (ι t x) = g x) :
    ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
      [FiniteDimensional K M],
      ∃ (N : ℕ) (idx : Fin N → Fin r), Nonempty (M ≃ₗ[B] ∀ a : Fin N, obj (idx a)) := by
  -- Harada-Sai bound: every chain of `m_hs` non-isomorphisms among `obj 0, ..., obj (r - 1)` is
  -- `0`.
  rcases basicEnd_radical_nilpotent (K := K) obj hsp hni with ⟨_, _, _, _, _, ⟨m_hs, hnil⟩⟩
  let A_tot := ∀ i : Fin r, obj i
  let embed : ∀ (i j : Fin r), (obj i →ₗ[B] obj j) → Module.End B A_tot := fun i j φ =>
    (LinearMap.single B obj j).comp (φ.comp (LinearMap.proj i))
  have hembed_J : ∀ (i j : Fin r) (φ : obj i →ₗ[B] obj j), i ≠ j →
      ∀ k : Fin r, ¬ IsUnit ((LinearMap.proj k).comp ((embed i j φ).comp (LinearMap.single B obj k))
        : Module.End B (obj k)) := fun i j φ hij k => by
    have hz : (LinearMap.proj k).comp ((embed i j φ).comp (LinearMap.single B obj k)) = 0 := by
      ext x; simp only [embed, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        LinearMap.zero_apply]
      by_cases hki : k = i
      · subst hki; simp [Pi.single_eq_of_ne hij]
      · have h0 : (Pi.single (M := obj) k x) i = 0 := Pi.single_eq_of_ne (Ne.symm hki) x
        change Pi.single (M := obj) j (φ ((Pi.single (M := obj) k x) i)) k = 0
        rw [h0, map_zero, Pi.single_zero, Pi.zero_apply]
    rw [hz]; let _ := (hsp k).1; exact not_isUnit_zero
  -- Iterated left-almost-split expansion shows every nonzero `M` contains some `obj i` as summand.
  have hsplit_one : ∀ (Y : Type u) [AddCommGroup Y] [Module K Y] [Module B Y]
      [IsScalarTower K B Y] [FiniteDimensional K Y], 0 < Module.finrank K Y →
      ∃ (i : Fin r) (g : obj i →ₗ[B] Y) (ret : Y →ₗ[B] obj i), ret.comp g = LinearMap.id := by
    intro Y _ _ _ _ _ hY; by_contra hno
    have hstep : ∀ (d : ℕ) (i : Fin r) (g : obj i →ₗ[B] Y), g ≠ 0 →
        ∃ (chn : Fin (d + 1) → Fin r) (h0 : chn 0 = i)
          (fs : ∀ s : Fin d, obj (chn s.castSucc) →ₗ[B] obj (chn s.succ)),
          (∀ s : Fin d, chn s.castSucc ≠ chn s.succ) ∧
          ∃ (g_end : obj (chn (Fin.last d)) →ₗ[B] Y) (x : obj (chn 0))
            (comp : obj (chn 0) →ₗ[B] obj (chn (Fin.last d))),
            (List.ofFn fun s : Fin d =>
              embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev)).prod
                (Pi.single (chn 0) x) (chn (Fin.last d)) = comp x ∧ g_end (comp x) ≠ 0 := by
      intro d; induction d with
      | zero =>
        intro i g hg
        have hex : ∃ x : obj i, g x ≠ 0 := by
          by_contra hall; exact hg (LinearMap.ext fun x => by by_contra hx; exact hall ⟨x, hx⟩)
        rcases hex with ⟨x, hx⟩
        exact ⟨fun _ => i, rfl, Fin.elim0, Fin.elim0, g, x, LinearMap.id,
          by simp [Pi.single_eq_same], hx⟩
      | succ d ih =>
        intro i g hg
        rcases ih i g hg with ⟨chn, rfl, fs, hne, g_end, x, comp, hprod, hgx⟩
        let j := chn (Fin.last d)
        rcases hlas j with ⟨m, mid, ι, hmid_ne, hfac⟩
        rcases hfac Y g_end (fun ⟨ret, hr⟩ => hno ⟨j, g_end, ret, hr⟩) with ⟨f, hf⟩
        have hex_t : ∃ t : Fin m, f t (ι t (comp x)) ≠ 0 := by
          by_contra hall
          refine hgx ?_; rw [← hf (comp x)]
          exact Finset.sum_eq_zero fun t _ => by by_contra ht; exact hall ⟨t, ht⟩
        rcases hex_t with ⟨t, ht⟩
        let chn' : Fin (d + 2) → Fin r := Fin.snoc chn (mid t)
        have hcs : ∀ s : Fin (d + 1), chn' s.castSucc = chn s := fun s => Fin.snoc_castSucc _ _ s
        have hls : chn' (Fin.last (d + 1)) = mid t := Fin.snoc_last _ _
        let castO : ∀ {a b : Fin r}, a = b → (obj a ≃ₗ[B] obj b)
          | _, _, rfl => LinearEquiv.refl B _
        let fs' : ∀ s : Fin (d + 1), obj (chn' s.castSucc) →ₗ[B] obj (chn' s.succ) :=
          Fin.lastCases
            ((castO hls.symm).toLinearMap.comp
              ((ι t).comp (castO (hcs (Fin.last d))).toLinearMap))
            (fun s => (castO (hcs s.succ).symm).toLinearMap.comp
              ((fs s).comp (castO (hcs s.castSucc)).toLinearMap))
        refine ⟨chn', hcs 0, fs', Fin.lastCases
            (by rw [hcs]; change j ≠ chn' (Fin.last (d + 1)); rw [hls]; exact hmid_ne t)
            (fun s => by rw [hcs]; change _ ≠ chn' s.succ.castSucc; rw [hcs]; exact hne s),
          hls.symm ▸ f t, (hcs 0).symm ▸ x, ?_⟩
        let comp' : obj (chn' 0) →ₗ[B] obj (chn' (Fin.last (d + 1))) :=
          (castO hls.symm).toLinearMap.comp (((ι t).comp comp).comp (castO (hcs 0)).toLinearMap)
        refine ⟨comp', ?_, ?_⟩
        · rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
          have hrev0 : (0 : Fin (d + 1)).rev = Fin.last d := Fin.ext (by simp)
          have hrevS : ∀ s : Fin d, s.succ.rev = s.rev.castSucc := Fin.rev_succ
          have htl : (fun s : Fin d => embed (chn' s.succ.rev.castSucc)
              (chn' s.succ.rev.succ) (fs' s.succ.rev)) =
              (fun s : Fin d => embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev)) := by
            funext s; rw [hrevS]; dsimp only [fs']; rw [Fin.lastCases_castSucc]
            exact (show ∀ (a b : Fin r) (h1 : a = chn s.rev.castSucc)
                (h2 : b = chn s.rev.succ),
                embed a b ((castO h2.symm).toLinearMap.comp
                  ((fs s.rev).comp (castO h1).toLinearMap)) =
                  embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev) from
              by rintro _ _ rfl rfl; rfl) _ _ (hcs s.rev.castSucc) (hcs s.rev.succ)
          rw [htl]
          have hps : Pi.single (M := obj) (chn' 0) ((hcs 0).symm ▸ x) = Pi.single (chn 0) x :=
            (show ∀ (a : Fin r) (h0 : a = chn 0),
                Pi.single (M := obj) a (h0.symm ▸ x) = Pi.single (chn 0) x from
              by rintro _ rfl; rfl) _ (hcs 0)
          rw [hps, hrev0]
          dsimp only [embed, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
          have hpi_eq : (List.ofFn fun s : Fin d =>
              embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev)).prod
              (Pi.single (chn 0) x) (chn' (Fin.last d).castSucc) =
              (hcs (Fin.last d)).symm ▸ comp x :=
            (show ∀ (b : Fin r) (hb : b = chn (Fin.last d)) (fn : ∀ k, obj k),
                fn (chn (Fin.last d)) = comp x → fn b = hb.symm ▸ comp x from
              by rintro _ rfl _ h; exact h) _ (hcs (Fin.last d)) _ hprod
          change Pi.single (M := obj) (chn' (Fin.last (d + 1)))
            (fs' (Fin.last d) ((List.ofFn fun s : Fin d =>
              embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev)).prod
              (Pi.single (chn 0) x) (chn' (Fin.last d).castSucc))) (chn' (Fin.last (d + 1))) = _
          rw [hpi_eq]
          change Pi.single (M := obj) (chn' (Fin.last (d + 1)))
            (fs' (Fin.last d) ((hcs (Fin.last d)).symm ▸ comp x)) (chn' (Fin.last (d + 1))) = _
          rw [Pi.single_eq_same]; dsimp only [fs', comp']; rw [Fin.lastCases_last]
          exact (show ∀ (a : Fin r) (h0 : a = chn 0) (b : Fin r) (h1 : b = chn (Fin.last d))
              (c : Fin r) (h2 : c = mid t),
              castO h2.symm (ι t (castO h1 (h1.symm ▸ comp x))) =
                castO h2.symm (ι t (comp (castO h0 (h0.symm ▸ x)))) from
            by rintro _ rfl _ rfl _ rfl; rfl)
            (chn' 0) (hcs 0) (chn' (Fin.last d).castSucc) (hcs (Fin.last d))
            (chn' (Fin.last (d + 1))) hls
        · dsimp only [comp']
          exact (show ∀ (a c : Fin r) (h0 : a = chn 0) (h2 : c = mid t),
              (h2.symm ▸ f t : obj c →ₗ[B] Y)
                (castO h2.symm (ι t (comp (castO h0 (h0.symm ▸ x))))) ≠ 0 from
            by rintro _ _ rfl rfl; exact ht) _ _ (hcs 0) hls
    rcases hnz Y hY with ⟨i₀, g₀, hg₀⟩
    rcases hstep m_hs i₀ g₀ hg₀ with ⟨chn, _, fs, hne, g_end, x, comp, hprod, hgx⟩
    have hzero := hnil (fun s => embed (chn s.rev.castSucc) (chn s.rev.succ) (fs s.rev))
      fun s => hembed_J _ _ (fs s.rev) (hne s.rev)
    rw [hzero, LinearMap.zero_apply, Pi.zero_apply] at hprod
    exact hgx (by rw [← hprod, map_zero])
  -- Strong induction on `Module.finrank K M` splitting off `obj i` at each step.
  have hind : ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module K M] [Module B M]
      [IsScalarTower K B M] [FiniteDimensional K M], Module.finrank K M ≤ d →
      ∃ (N : ℕ) (idx : Fin N → Fin r), Nonempty (M ≃ₗ[B] ∀ a : Fin N, obj (idx a)) := by
    intro d; induction d with
    | zero =>
      intro M _ _ _ _ _ hd
      have h0 : Module.finrank K M = 0 := Nat.le_zero.mp hd
      have _ : Subsingleton M := Module.finrank_zero_iff.mp h0
      exact ⟨0, Fin.elim0, ⟨{
        toFun := fun _ a => Fin.elim0 a
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun a => Fin.elim0 a
        map_add' := fun _ _ => funext fun a => Fin.elim0 a
        map_smul' := fun _ _ => funext fun a => Fin.elim0 a }⟩⟩
    | succ d ih =>
      intro M _ _ _ _ _ hd
      rcases Nat.eq_zero_or_pos (Module.finrank K M) with h0 | hmpos
      · exact ih M (by omega)
      · rcases hsplit_one M hmpos with ⟨i, g, ret, hrg⟩
        let Ksub := LinearMap.ker ret
        let KsubK : Submodule K M := Ksub.restrictScalars K
        have _ : FiniteDimensional K Ksub := show FiniteDimensional K KsubK from inferInstance
        let splitEq : M ≃ₗ[B] obj i × Ksub :=
          { toFun := fun m => (ret m, ⟨m - g (ret m), by
              change ret (m - g (ret m)) = 0
              rw [map_sub, show ret (g (ret m)) = (ret.comp g) (ret m) from rfl, hrg]
              exact sub_self _⟩)
            invFun := fun p => g p.1 + p.2.1
            left_inv := fun m => by dsimp only; abel
            right_inv := fun ⟨x, ⟨k, hk⟩⟩ => Prod.ext
              (by dsimp only; rw [map_add, show ret (g x) = (ret.comp g) x from rfl, hrg,
                    show ret k = 0 from hk, add_zero]; rfl)
              (Subtype.ext (by
                dsimp only; rw [map_add, show ret (g x) = (ret.comp g) x from rfl, hrg,
                  show ret k = 0 from hk, add_zero]; change g x + k - g x = k; abel))
            map_add' := fun m₁ m₂ => Prod.ext (ret.map_add m₁ m₂)
              (Subtype.ext (show m₁ + m₂ - g (ret (m₁ + m₂)) =
                (m₁ - g (ret m₁)) + (m₂ - g (ret m₂)) by rw [ret.map_add, g.map_add]; abel))
            map_smul' := fun b m => Prod.ext (ret.map_smul b m)
              (Subtype.ext (show b • m - g (ret (b • m)) = b • (m - g (ret m)) by
                rw [ret.map_smul, g.map_smul, smul_sub])) }
        let splitEqK : M ≃ₗ[K] obj i × KsubK :=
          { toFun := fun m => ((splitEq m).1, ⟨(splitEq m).2.1, (splitEq m).2.2⟩)
            invFun := fun p => splitEq.symm (p.1, ⟨p.2.1, p.2.2⟩)
            left_inv := splitEq.left_inv
            right_inv := fun ⟨a, ⟨k, hk⟩⟩ => by
              have := splitEq.right_inv (a, ⟨k, hk⟩)
              exact Prod.ext (congrArg Prod.fst this)
                (Subtype.ext (congrArg (fun q => q.2.1) this))
            map_add' := fun m₁ m₂ => by
              have := splitEq.map_add m₁ m₂
              exact Prod.ext (congrArg Prod.fst this)
                (Subtype.ext (congrArg (fun q => q.2.1) this))
            map_smul' := fun c m => by
              rw [← algebraMap_smul B c m]
              have := splitEq.map_smul (algebraMap K B c) m
              exact Prod.ext
                ((congrArg Prod.fst this).trans (algebraMap_smul B c _))
                (Subtype.ext ((congrArg (fun q => q.2.1) this).trans (algebraMap_smul B c _))) }
        have hfr : Module.finrank K M = Module.finrank K (obj i) + Module.finrank K Ksub := by
          rw [LinearEquiv.finrank_eq splitEqK, Module.finrank_prod]; rfl
        have := hpos i
        rcases ih Ksub (by omega) with ⟨N, idx, ⟨eK⟩⟩
        let idx' : Fin (N + 1) → Fin r := Fin.cases i idx
        refine ⟨N + 1, idx', ⟨splitEq.trans
          { toFun := fun p a => Fin.cases (motive := fun c => obj (idx' c)) p.1 (eK p.2) a
            invFun := fun f => (f 0, eK.symm fun a => f a.succ)
            left_inv := fun ⟨x, k⟩ => Prod.ext rfl (eK.symm_apply_apply k)
            right_inv := fun f => funext fun a => Fin.cases rfl
              (fun b => congrFun (eK.apply_symm_apply _) b) a
            map_add' := fun p₁ p₂ => funext fun a => Fin.cases rfl
              (fun b => congrFun (eK.map_add p₁.2 p₂.2) b) a
            map_smul' := fun b p => funext fun a => Fin.cases rfl
              (fun c => congrFun (eK.map_smul b p.2) c) a }⟩⟩
  exact fun M _ _ _ _ _ => hind (Module.finrank K M) M le_rfl

lemma treePathU {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (v w : V) : ∃! _ : G.Path v w, True := by
  rcases hG.existsUnique_path v w with ⟨p, hp, hu⟩
  exact ⟨⟨p, hp⟩, trivial, fun q _ => Subtype.ext (hu q.1 q.2)⟩

private lemma walkTakeSub {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b c : V} (p : G.Walk a b) (h : c ∈ p.support) :
    (p.takeUntil c h).support ⊆ p.support := fun x hx => by
  rw [← p.take_spec h, SimpleGraph.Walk.support_append]
  exact List.mem_append_left _ hx

private lemma walkDropSub {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b c : V} (p : G.Walk a b) (h : c ∈ p.support) :
    (p.dropUntil c h).support ⊆ p.support := fun x hx => by
  have hsp := p.take_spec h
  rw [← SimpleGraph.Walk.cons_tail_support] at hx
  rcases List.mem_cons.mp hx with rfl | htl
  · exact h
  · rw [← hsp, SimpleGraph.Walk.support_append]; exact List.mem_append_right _ htl

private lemma treePathEq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {v w : V} (p q : G.Path v w) : p = q :=
  (treePathU hG v w).unique trivial trivial

/-! ### Section 7B: Ribbon Brauer trees, Green walk single-cycle theorem, and Cartan determinant -/

/-- Predecessor dart `(T.cyc d.fst)⁻¹` around the same vertex `d.fst` in a Brauer tree `T`. -/
def btPrev (T : BrauerTree) (d : T.tree.Dart) : T.tree.Dart :=
  ⟨(d.fst, ((T.cyc d.fst).symm ⟨d.snd, d.adj⟩).1), ((T.cyc d.fst).symm ⟨d.snd, d.adj⟩).2⟩

lemma btNext_prev (T : BrauerTree) (d : T.tree.Dart) : T.nextDart (btPrev T d) = d := by
  rcases d with ⟨⟨v, w⟩, h⟩; dsimp only [BrauerTree.nextDart, btPrev]
  apply SimpleGraph.Dart.ext; exact Prod.ext rfl
    (congrArg Subtype.val ((T.cyc v).apply_symm_apply ⟨w, h⟩))

lemma btPrev_next (T : BrauerTree) (d : T.tree.Dart) : btPrev T (T.nextDart d) = d := by
  rcases d with ⟨⟨v, w⟩, h⟩; dsimp only [BrauerTree.nextDart, btPrev]
  apply SimpleGraph.Dart.ext; exact Prod.ext rfl
    (congrArg Subtype.val ((T.cyc v).symm_apply_apply ⟨w, h⟩))

/-- Ribbon successor permutation on the darts of a Brauer tree `T`. -/
def btNextEquiv (T : BrauerTree) : Equiv.Perm T.tree.Dart :=
  { toFun := T.nextDart, invFun := btPrev T,
    left_inv := btPrev_next T, right_inv := btNext_prev T }

/-- Every vertex of a Brauer tree has degree `≥ 1` and valency `≥ 1`, and `T.nextDart` has exact
orbit size `T.degree d.fst` and period dividing `T.valency d.fst`. -/
lemma btValency_spec (T : BrauerTree) :
    (1 ≤ T.numEdges) ∧
    (∀ v : T.V, 1 ≤ T.vertexMult v ∧ 1 ≤ T.degree v ∧ 1 ≤ T.valency v) ∧
    (∀ (d : T.tree.Dart) (k : ℕ),
      ((T.nextDart)^[k] d).fst = d.fst ∧
      ((T.nextDart)^[k] d = d ↔ T.degree d.fst ∣ k)) ∧
    (∀ d : T.tree.Dart, (T.nextDart)^[T.valency d.fst] d = d ∧
      (btPrev T)^[T.valency d.fst] d = d) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  rcases T.hasEdge with ⟨v₀, w₀, h₀⟩
  have he1 : 1 ≤ T.numEdges :=
    Finset.card_pos.mpr ⟨⟨s(v₀, w₀), h₀⟩, Finset.mem_univ _⟩
  have hvm : ∀ v, 1 ≤ T.vertexMult v := fun v => by
    dsimp only [BrauerTree.vertexMult]; split_ifs; exacts [T.mult_pos, le_rfl]
  have hdeg : ∀ v, 1 ≤ T.degree v := fun v => by
    have hex : ∃ w, T.tree.Adj v w := by
      by_cases hv : v = v₀
      · exact ⟨w₀, hv ▸ h₀⟩
      · rcases T.isTree.connected v v₀ with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hv
        | cons ha _ => exact ⟨_, ha⟩
    rcases hex with ⟨w, hw⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  have hval : ∀ v, 1 ≤ T.valency v := fun v => Nat.mul_pos (hvm v) (hdeg v)
  have hiter : ∀ (d : T.tree.Dart) (k : ℕ),
      (T.nextDart)^[k] d =
        ⟨(d.fst, ((T.cyc d.fst ^ k) ⟨d.snd, d.adj⟩).1), ((T.cyc d.fst ^ k) ⟨d.snd, d.adj⟩).2⟩ := by
    intro d k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  have hper : ∀ (d : T.tree.Dart) (k : ℕ), (T.nextDart)^[k] d = d ↔ T.degree d.fst ∣ k := by
    intro d k
    let v := d.fst
    let x₀ : {w : T.V // T.tree.Adj v w} := ⟨d.snd, d.adj⟩
    let deg := T.degree v
    have hdp : 0 < deg := hdeg v
    have hinj_lt : ∀ a < deg, ∀ b < deg, (T.cyc v ^ a) x₀ = (T.cyc v ^ b) x₀ → a = b := by
      by_contra hni
      have hex_p : ∃ p, 0 < p ∧ p < deg ∧ (T.cyc v ^ p) x₀ = x₀ := by
        have : ∃ a b, a < deg ∧ b < deg ∧ a < b ∧ (T.cyc v ^ a) x₀ = (T.cyc v ^ b) x₀ := by
          by_contra hall; apply hni; intro a ha b hb he
          rcases lt_trichotomy a b with h | h | h
          · exact absurd ⟨a, b, ha, hb, h, he⟩ hall
          · exact h
          · exact absurd ⟨b, a, hb, ha, h, he.symm⟩ hall
        rcases this with ⟨a, b, _, hb, hab, he⟩
        refine ⟨b - a, by omega, by omega, (T.cyc v ^ a).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, he]
      rcases hex_p with ⟨p, hp0, hplt, hpx⟩
      have hmod : ∀ n, (T.cyc v ^ n) x₀ = (T.cyc v ^ (n % p)) x₀ := fun n => by
        have hmul : ∀ q, (T.cyc v ^ (p * q)) x₀ = x₀ := by
          intro q; induction q with
          | zero => rfl
          | succ q ihq => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ihq]
        conv_lhs => rw [← Nat.div_add_mod n p, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      have hsurj : Function.Surjective (fun r : Fin p => (T.cyc v ^ r.1) x₀) := fun y => by
        rcases T.cyc_transitive v x₀ y with ⟨n, rfl⟩
        exact ⟨⟨n % p, Nat.mod_lt _ hp0⟩, (hmod n).symm⟩
      have hle : deg ≤ Fintype.card (Fin p) := Fintype.card_le_of_surjective _ hsurj
      rw [Fintype.card_fin] at hle; exact not_le_of_gt hplt hle
    have hpow_deg : (T.cyc v ^ deg) x₀ = x₀ := by
      let fn : Fin deg → {w : T.V // T.tree.Adj v w} := fun r => (T.cyc v ^ r.1) x₀
      have hfn_inj : Function.Injective fn := fun a b h => Fin.ext (hinj_lt a.1 a.2 b.1 b.2 h)
      have hfn_surj : Function.Surjective fn :=
        ((Fintype.bijective_iff_injective_and_card fn).mpr
          ⟨hfn_inj, Fintype.card_fin deg⟩).2
      rcases hfn_surj ((T.cyc v ^ deg) x₀) with ⟨r, hr⟩
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrp
      · rw [← hr]; change (T.cyc v ^ r.1) x₀ = x₀; rw [hr0]; rfl
      · exfalso
        have hsh : (T.cyc v ^ (deg - r.1)) x₀ = x₀ := (T.cyc v ^ r.1).injective (by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show r.1 + (deg - r.1) = deg by omega, ← hr])
        exact (show deg - r.1 ≠ 0 by omega) (hinj_lt _ (by omega) 0 hdp hsh)
    have hmul : ∀ q, (T.cyc v ^ (deg * q)) x₀ = x₀ := by
      intro q; induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_deg, ihq]
    have hred : (T.cyc v ^ k) x₀ = (T.cyc v ^ (k % deg)) x₀ := by
      conv_lhs => rw [← Nat.div_add_mod k deg, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    have heq_iff : (T.nextDart)^[k] d = d ↔ (T.cyc v ^ k) x₀ = x₀ := by
      rw [hiter]
      refine ⟨fun h => Subtype.ext (congrArg (fun z : T.tree.Dart => z.snd) h),
        fun h => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg Subtype.val h))⟩
    rw [heq_iff, hred, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => hinj_lt _ (Nat.mod_lt _ hdp) 0 hdp h, fun h => by rw [h]; rfl⟩
  have hval_nxt : ∀ d : T.tree.Dart, (T.nextDart)^[T.valency d.fst] d = d :=
    fun d => (hper d _).mpr (dvd_mul_left _ _)
  refine ⟨he1, fun v => ⟨hvm v, hdeg v, hval v⟩,
    fun d k => ⟨by rw [hiter], hper d k⟩, fun d => ⟨hval_nxt d, ?_⟩⟩
  have hinj : Function.Injective ((T.nextDart)^[T.valency d.fst]) :=
    (btNextEquiv T).injective.iterate _
  apply hinj
  have hcan : ∀ (n : ℕ) (x : T.tree.Dart), (T.nextDart)^[n] ((btPrev T)^[n] x) = x := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        btNext_prev, ih]
  rw [hcan, hval_nxt]

/-- Canonical bipartite `2`-coloring of `T.tree` with `btColor T T.vStar = false` (parity of the
unique simple-path distance from `T.vStar`). -/
noncomputable def btColor (T : BrauerTree) (v : T.V) : Bool :=
  ((Classical.choose (treePathU T.isTree v T.vStar)).1.length % 2 == 1)

lemma btColor_adj (T : BrauerTree) {v w : T.V} (h : T.tree.Adj v w) :
    btColor T w = !btColor T v := by
  classical
  rcases treePathU T.isTree v T.vStar with ⟨pv, _, hpvU⟩
  rcases treePathU T.isTree w T.vStar with ⟨pw, _, hpwU⟩
  have hpv : Classical.choose (treePathU T.isTree v T.vStar) = pv :=
    hpvU _ (Classical.choose_spec (treePathU T.isTree v T.vStar)).1
  have hpw : Classical.choose (treePathU T.isTree w T.vStar) = pw :=
    hpwU _ (Classical.choose_spec (treePathU T.isTree w T.vStar)).1
  have hlen : pw.1.length = pv.1.length + 1 ∨ pv.1.length = pw.1.length + 1 := by
    by_cases hmem : v ∈ pw.1.support
    · have hw' : SimpleGraph.Walk.cons h.symm pv.1 = pw.1 := by
        have hnp : w ∉ pv.1.support := fun hwm => by
          -- If both `v ∈ pw` and `w ∈ pv`, `pw.takeUntil v = .cons h.symm nil`.
          have h1 : pw.1.dropUntil v hmem = pv.1 :=
            congrArg Subtype.val (hpvU ⟨_, pw.2.dropUntil hmem⟩ trivial)
          have hsup := (walkDropSub pw.1 hmem) (h1.symm ▸ hwm)
          have hnd := pw.2.support_nodup
          have hsp := SimpleGraph.Walk.take_spec pw.1 hmem
          rcases pw with ⟨pw_w, hpw_p⟩
          cases pw_w with
          | nil => exact T.tree.loopless.irrefl _ (List.mem_singleton.mp hmem ▸ h)
          | cons ha tl =>
            have hne : w ≠ v := T.tree.ne_of_adj h.symm
            have hmem_tl : v ∈ tl.support :=
              (List.mem_cons.mp hmem).resolve_left hne.symm
            have hdrop_tl : (SimpleGraph.Walk.cons ha tl).dropUntil v hmem =
                tl.dropUntil v hmem_tl := by
              dsimp only [SimpleGraph.Walk.dropUntil]; rw [dif_neg hne]
            have hwm' : w ∈ (tl.dropUntil v hmem_tl).support := by
              rw [← hdrop_tl]; exact h1.symm ▸ hwm
            exact (List.nodup_cons.mp hnd).1 (walkDropSub tl hmem_tl hwm')
        exact congrArg Subtype.val (hpwU ⟨_, SimpleGraph.Walk.IsPath.cons pv.2 hnp⟩ trivial)
      exact Or.inl (by rw [← hw']; rfl)
    · have hv' : SimpleGraph.Walk.cons h pw.1 = pv.1 :=
        congrArg Subtype.val (hpvU ⟨_, SimpleGraph.Walk.IsPath.cons pw.2 hmem⟩ trivial)
      exact Or.inr (by rw [← hv']; rfl)
  dsimp only [btColor]; rw [hpv, hpw]
  have hflip : ∀ k : ℕ, ((k + 1) % 2 == 1) = !(k % 2 == 1) := fun k => by
    by_cases hk : k % 2 = 1
    · have hk0 : (k + 1) % 2 ≠ 1 := by omega
      simp [hk, hk0]
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
  rcases hlen with hl | hl
  · rw [hl, hflip]
  · rw [hl, hflip, Bool.not_not]

/-- Green walk `btGreen T d = (T.nextDart d).symm` around the ribbon tree `T`: flips `btColor` at
every step and acts as a single `(2 * T.numEdges)`-cycle on `T.tree.Dart` (proved by leaf-stripping
induction on the finite tree `T.tree`). -/
def btGreen (T : BrauerTree) (d : T.tree.Dart) : T.tree.Dart :=
  (T.nextDart d).symm

private lemma btGreen_single_cycle (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    (Fintype.card T.tree.Dart = 2 * T.numEdges) ∧
    (∀ d : T.tree.Dart, btColor T (btGreen T d).fst = !btColor T d.fst) ∧
    (∀ d₁ d₂ : T.tree.Dart, ∃ k : ℕ, (btGreen T)^[k] d₁ = d₂) := by
  -- Abstract ribbon-tree Green-walk transitivity by induction on `Fintype.card V`.
  have htrans : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsTree → Fintype.card V = n →
      ∀ (cyc : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}),
        (∀ v x y, ∃ k : ℕ, (cyc v ^ k) x = y) →
        let gr : G.Dart → G.Dart := fun d =>
          ⟨((cyc d.fst ⟨d.snd, d.adj⟩).1, d.fst), (cyc d.fst ⟨d.snd, d.adj⟩).2.symm⟩
        ∀ d₁ d₂ : G.Dart, ∃ k : ℕ, gr^[k] d₁ = d₂ := by
    intro n; induction n with
    | zero => intro V _ _ G _ _ _ _ _ _ d₁; exact (Fintype.card_eq_zero_iff.mp ‹_›).elim' d₁.fst
    | succ n ih =>
      intro V _ _ G _ hG hn cyc hcyc gr
      rcases le_or_gt n 1 with hn1 | hn2
      · -- `|V| ≤ 2`: at most `2` darts `d` and `d.symm`, and `gr d = d.symm`.
        intro d₁ d₂
        have h2 : n = 1 := by
          have hne := G.ne_of_adj d₁.adj
          have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨d₁.fst, d₁.snd, hne⟩
          omega
        have huniv : ∀ v : V, v = d₁.fst ∨ v = d₁.snd := fun v => by
          by_contra hnv
          have hc : ({d₁.fst, d₁.snd, v} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h); · exact G.ne_of_adj d₁.adj h
                · exact hnv (Or.inl h.symm)),
              Finset.card_insert_of_notMem (by
                rw [Finset.mem_singleton]; intro h; exact hnv (Or.inr h.symm)),
              Finset.card_singleton]
          have := Finset.card_le_univ ({d₁.fst, d₁.snd, v} : Finset V); omega
        have hgr1 : gr d₁ = d₁.symm := by
          rcases huniv (cyc d₁.fst ⟨d₁.snd, d₁.adj⟩).1 with h | h
          · exact absurd (h ▸ (cyc d₁.fst ⟨d₁.snd, d₁.adj⟩).2) (G.loopless.irrefl _)
          · ext <;> [exact h; rfl]
        rcases huniv d₂.fst with h1 | h1 <;> rcases huniv d₂.snd with h2' | h2'
        · exact absurd (h1 ▸ h2' ▸ d₂.adj) (G.loopless.irrefl _)
        · exact ⟨0, by ext <;> [exact h1.symm; exact h2'.symm]⟩
        · exact ⟨1, by rw [Function.iterate_one, hgr1]; ext <;> [exact h1.symm; exact h2'.symm]⟩
        · exact absurd (h1 ▸ h2' ▸ d₂.adj) (G.loopless.irrefl _)
      · -- `|V| = n + 1 ≥ 3`: pick a leaf `u` (endpoint of a maximum-length simple path in `G`).
        have hleaf : ∃ (u p : V), G.Adj u p ∧ ∀ w, G.Adj u w → w = p := by
          have hmax : ∃ (k : ℕ) (a b : V) (w : G.Walk a b), w.IsPath ∧ w.length = k ∧
              ∀ (a' b' : V) (w' : G.Walk a' b'), w'.IsPath → w'.length ≤ k := by
            have hbdd : ∀ (a b : V) (w : G.Walk a b), w.IsPath → w.length ≤ n := fun a b w hw => by
              have := hw.support_nodup.length_le_card
              rw [SimpleGraph.Walk.length_support] at this; omega
            classical
            let S : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
              ∃ (a b : V) (w : G.Walk a b), w.IsPath ∧ w.length = k
            have hSne : S.Nonempty := by
              rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V) with ⟨v₀⟩
              exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                v₀, v₀, .nil, .nil, rfl⟩⟩
            have hm := Finset.max'_mem S hSne
            simp only [S, Finset.mem_filter, Finset.mem_range] at hm
            rcases hm.2 with ⟨a, b, w, hw, hwk⟩
            exact ⟨S.max' hSne, a, b, w, hw, hwk, fun a' b' w' hw' =>
              Finset.le_max' S w'.length (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by have := hbdd _ _ _ hw'; omega), a', b', w', hw', rfl⟩)⟩
          rcases hmax with ⟨k, u, b, w, hw, rfl, htop⟩
          cases w with
          | nil =>
            rcases Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V) with ⟨x, y, hxy⟩
            rcases treePathU hG x y with ⟨p, _, _⟩
            cases hp : p.1 with
            | nil => exact absurd rfl hxy
            | cons ha tl =>
              have := htop x y p.1 p.2; rw [hp] at this; simp at this
          | cons ha tl =>
            rename_i p
            refine ⟨u, p, ha, fun z huz => ?_⟩
            by_contra hzp
            by_cases hz_mem : z ∈ (SimpleGraph.Walk.cons ha tl).support
            · have hmem_tl : z ∈ tl.support :=
                (List.mem_cons.mp hz_mem).resolve_left (G.ne_of_adj huz).symm
              have hp1 : (tl.takeUntil z hmem_tl).IsPath := hw.of_cons.takeUntil hmem_tl
              have hu_not : u ∉ (tl.takeUntil z hmem_tl).support := fun hum =>
                (List.nodup_cons.mp hw.support_nodup).1 (walkTakeSub tl hmem_tl hum)
              let q1 : G.Path u z := ⟨SimpleGraph.Walk.cons ha (tl.takeUntil z hmem_tl),
                SimpleGraph.Walk.IsPath.cons hp1 hu_not⟩
              let q2 : G.Path u z := ⟨SimpleGraph.Walk.cons huz .nil,
                SimpleGraph.Walk.IsPath.cons .nil (by simp [G.ne_of_adj huz])⟩
              have hgv := congrArg (fun r : G.Path u z => r.1.getVert 1) (treePathEq hG q2 q1)
              exact hzp (by simpa [q1, q2] using hgv)
            · have := htop z b (SimpleGraph.Walk.cons huz.symm (.cons ha tl))
                (hw.cons hz_mem)
              simp at this
        rcases hleaf with ⟨u, p, hup, hleaf_u⟩
        -- Strip leaf `u` to get a ribbon tree `G'` on `V' = {v : V // v ≠ u}` of size `n`.
        let V' := {v : V // v ≠ u}
        let G' : SimpleGraph V' := G.comap Subtype.val
        have hV'_card : Fintype.card V' = n := by
          classical
          have h1 := Fintype.card_subtype_compl (fun v : V => v = u)
          have h2 : Fintype.card {v : V // v = u} = 1 := Fintype.card_subtype_eq u
          change Fintype.card V' = Fintype.card V - Fintype.card {v : V // v = u} at h1
          omega
        have hG' : G'.IsTree := by
          have _ : Nonempty V' := ⟨⟨p, (G.ne_of_adj hup).symm⟩⟩
          refine ⟨⟨fun a b => ?_⟩, fun a c hc => ?_⟩
          · rcases treePathU hG a.1 b.1 with ⟨pw, _, _⟩
            have hnu : ∀ x ∈ pw.1.support, x ≠ u := by
              intro x hx hxu; rw [hxu] at hx
              have hnd := pw.2.support_nodup
              -- `u` cannot be start (`a.2`), end (`b.2`), or interior (both neighbors `= p`.)
              have aux : ∀ {x₀ y₀ : V} (q : G.Walk x₀ y₀), q.IsPath → x₀ ≠ u → y₀ ≠ u →
                  u ∉ q.support := by
                intro x₀ y₀ q; induction q with
                | nil => intro _ hxu _; simp [Ne.symm hxu]
                | cons h1 q1 ihq =>
                  rename_i x₁ z₁ _
                  intro hqp hxu hyu hmem
                  have hmem1 : u ∈ q1.support := (List.mem_cons.mp hmem).resolve_left hxu.symm
                  by_cases hzu : z₁ = u
                  · subst hzu
                    cases q1 with
                    | nil => exact hyu rfl
                    | cons h2 q2 =>
                      have hxw : x₁ = _ := (hleaf_u x₁ h1.symm).trans (hleaf_u _ h2).symm
                      exact (List.nodup_cons.mp hqp.support_nodup).1
                        (List.mem_cons_of_mem _ (hxw ▸ SimpleGraph.Walk.start_mem_support q2))
                  · exact ihq hqp.of_cons hzu hyu hmem1
              exact aux pw.1 pw.2 a.2 b.2 hx
            have liftW : ∀ {x y : V} (q : G.Walk x y) (hq : ∀ z ∈ q.support, z ≠ u),
                G'.Walk ⟨x, hq x q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩ := by
              intro x y q; induction q with
              | nil => intro _; exact .nil
              | cons h1 q1 ihq =>
                rename_i a₁ b₁ _
                intro hq
                have hadj' : G'.Adj ⟨a₁, hq a₁ (List.mem_cons_self ..)⟩
                    ⟨b₁, hq b₁ (List.mem_cons_of_mem _ q1.start_mem_support)⟩ := h1
                exact SimpleGraph.Walk.cons hadj'
                  (ihq fun z hz => hq z (List.mem_cons_of_mem _ hz))
            exact ⟨liftW pw.1 hnu⟩
          · let homG : G' →g G := ⟨Subtype.val, fun h => h⟩
            exact hG.isAcyclic (c.map homG) (hc.map fun _ _ h => Subtype.ext h)
        -- Splice `u` out of `cyc p`: `cyc' p x = if cyc p x = u then cyc p u else cyc p x`.
        have hp_ne_u : p ≠ u := (G.ne_of_adj hup).symm
        have hp_other : ∃ q : V, G.Adj p q ∧ q ≠ u := by
          rcases Fintype.exists_ne_of_one_lt_card (α := V')
            (by rw [hV'_card]; omega) ⟨p, hp_ne_u⟩ with
            ⟨⟨q, hqu⟩, hqp⟩
          rcases hG'.connected ⟨p, hp_ne_u⟩ ⟨q, hqu⟩ with ⟨w⟩
          cases w with
          | nil => exact absurd rfl hqp.symm
          | cons ha _ => rename_i z _; exact ⟨z.1, ha, z.2⟩
        have hcyc_pu_ne : (cyc p ⟨u, hup.symm⟩).1 ≠ u := fun he => by
          rcases hp_other with ⟨q, hpq, hqu⟩
          rcases hcyc p ⟨u, hup.symm⟩ ⟨q, hpq⟩ with ⟨k, hk⟩
          have hfix : ∀ m, (cyc p ^ m) ⟨u, hup.symm⟩ = ⟨u, hup.symm⟩ := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm]; exact Subtype.ext he
          rw [hfix k] at hk; exact hqu (congrArg Subtype.val hk).symm
        let cyc' : ∀ v : V', Equiv.Perm {w : V' // G'.Adj v w} := fun v =>
          { toFun := fun ⟨w, hw⟩ =>
              let nx := cyc v.1 ⟨w.1, hw⟩
              if hnu : nx.1 = u then
                let nx2 := cyc v.1 nx
                ⟨⟨nx2.1, fun h2 => by
                  have hadj1 : G.Adj v.1 u := (show ∀ z, nx.1 = z → G.Adj v.1 z from
                    by rintro _ rfl; exact nx.2) u hnu
                  have hvp : v.1 = p := hleaf_u v.1 hadj1.symm
                  subst hvp
                  have hnx : nx = ⟨u, hup.symm⟩ := Subtype.ext hnu
                  exact hcyc_pu_ne (hnx ▸ h2)⟩, (nx2.2 : G.Adj v.1 nx2.1)⟩
              else ⟨⟨nx.1, hnu⟩, (nx.2 : G.Adj v.1 nx.1)⟩
            invFun := fun ⟨w, hw⟩ =>
              let pr := (cyc v.1).symm ⟨w.1, hw⟩
              if hpu : pr.1 = u then
                let pr2 := (cyc v.1).symm pr
                ⟨⟨pr2.1, fun h2 => by
                  have : pr = pr2 := Subtype.ext (hpu.trans h2.symm)
                  have := congrArg (cyc v.1) this
                  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
                  exact w.2 (congrArg Subtype.val this ▸ hpu)⟩, (pr2.2 : G.Adj v.1 pr2.1)⟩
              else ⟨⟨pr.1, hpu⟩, (pr.2 : G.Adj v.1 pr.1)⟩
            left_inv := fun ⟨w, hw⟩ => by
              dsimp only
              by_cases h1 : (cyc v.1 ⟨w.1, hw⟩).1 = u
              · rw [dif_pos h1]; dsimp only
                have h1' : ((cyc v.1).symm (cyc v.1 (cyc v.1 ⟨w.1, hw⟩))).1 = u := by
                  rw [Equiv.symm_apply_apply]; exact h1
                rw [dif_pos h1']
                apply Subtype.ext; apply Subtype.ext
                change ((cyc v.1).symm ((cyc v.1).symm (cyc v.1 (cyc v.1 ⟨w.1, hw⟩)))).1 = w.1
                rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              · rw [dif_neg h1]; dsimp only
                have h1' : ((cyc v.1).symm (cyc v.1 ⟨w.1, hw⟩)).1 ≠ u := by
                  rw [Equiv.symm_apply_apply]; exact w.2
                rw [dif_neg h1']
                apply Subtype.ext; apply Subtype.ext
                change ((cyc v.1).symm (cyc v.1 ⟨w.1, hw⟩)).1 = w.1
                rw [Equiv.symm_apply_apply]
            right_inv := fun ⟨w, hw⟩ => by
              dsimp only
              by_cases h1 : ((cyc v.1).symm ⟨w.1, hw⟩).1 = u
              · rw [dif_pos h1]; dsimp only
                have h1' : (cyc v.1 ((cyc v.1).symm ((cyc v.1).symm ⟨w.1, hw⟩))).1 = u := by
                  rw [Equiv.apply_symm_apply]; exact h1
                rw [dif_pos h1']
                apply Subtype.ext; apply Subtype.ext
                change (cyc v.1 (cyc v.1 ((cyc v.1).symm ((cyc v.1).symm ⟨w.1, hw⟩)))).1 = w.1
                rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              · rw [dif_neg h1]; dsimp only
                have h1' : (cyc v.1 ((cyc v.1).symm ⟨w.1, hw⟩)).1 ≠ u := by
                  rw [Equiv.apply_symm_apply]; exact w.2
                rw [dif_neg h1']
                apply Subtype.ext; apply Subtype.ext
                change (cyc v.1 ((cyc v.1).symm ⟨w.1, hw⟩)).1 = w.1
                rw [Equiv.apply_symm_apply] }
        have hcyc'_tr : ∀ v x y, ∃ k : ℕ, (cyc' v ^ k) x = y := fun v x y => by
          rcases hcyc v.1 ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ with ⟨k, hk⟩
          have step : ∀ (m : ℕ) (a : {w : V' // G'.Adj v w}),
              ((cyc v.1 ^ m) ⟨a.1.1, a.2⟩).1 ≠ u →
              ∃ r : ℕ, ((cyc' v ^ r) a).1.1 = ((cyc v.1 ^ m) ⟨a.1.1, a.2⟩).1 := by
            intro m; induction m using Nat.strong_induction_on with
            | h m ihm =>
              rcases m with _ | m
              · intro a _; exact ⟨0, rfl⟩
              intro a hne
              by_cases h1 : (cyc v.1 ⟨a.1.1, a.2⟩).1 = u
              · rcases m with _ | m'
                · exact absurd h1 hne
                · have hstep1 : ((cyc' v) a).1.1 = ((cyc v.1 ^ 2) ⟨a.1.1, a.2⟩).1 := by
                    dsimp only [cyc', Equiv.coe_fn_mk]; rw [dif_pos h1]; rfl
                  have heq2 : (cyc v.1 ^ m') ⟨((cyc' v) a).1.1, ((cyc' v) a).2⟩ =
                      (cyc v.1 ^ (m' + 1 + 1)) ⟨a.1.1, a.2⟩ := by
                    rw [show m' + 1 + 1 = m' + 2 by omega, pow_add, Equiv.Perm.mul_apply]
                    exact congrArg (⇑(cyc v.1 ^ m')) (Subtype.ext hstep1)
                  have _ : m' < m' + 1 := Nat.lt_succ_self m'
                  rcases ihm m' (by omega) (cyc' v a) (by rwa [heq2]) with ⟨r, hr⟩
                  refine ⟨r + 1, ?_⟩
                  rw [pow_succ, Equiv.Perm.mul_apply, hr]; exact congrArg Subtype.val heq2
              · have hstep1 : ((cyc' v) a).1.1 = (cyc v.1 ⟨a.1.1, a.2⟩).1 := by
                  dsimp only [cyc', Equiv.coe_fn_mk]; rw [dif_neg h1]
                rcases ihm m (Nat.lt_succ_self m) (cyc' v a) (by
                  have : (cyc v.1 ^ m) ⟨((cyc' v) a).1.1, ((cyc' v) a).2⟩ =
                      (cyc v.1 ^ (m + 1)) ⟨a.1.1, a.2⟩ := by
                    rw [pow_succ, Equiv.Perm.mul_apply]; congr 1; exact Subtype.ext hstep1
                  rwa [this]) with ⟨r, hr⟩
                refine ⟨r + 1, ?_⟩
                rw [pow_succ, Equiv.Perm.mul_apply, hr, pow_succ, Equiv.Perm.mul_apply]
                congr 2; exact Subtype.ext hstep1
          rcases step k x (by rw [hk]; exact y.1.2) with ⟨r, hr⟩
          exact ⟨r, Subtype.ext (Subtype.ext (by rw [hr, hk]))⟩
        let gr' : G'.Dart → G'.Dart := fun d =>
          ⟨((cyc' d.fst ⟨d.snd, d.adj⟩).1, d.fst), (cyc' d.fst ⟨d.snd, d.adj⟩).2.symm⟩
        let embD : G'.Dart → G.Dart := fun d => ⟨(d.fst.1, d.snd.1), d.adj⟩
        have hgr_u : gr ⟨(u, p), hup⟩ = ⟨(p, u), hup.symm⟩ := by
          have : (cyc u ⟨p, hup⟩).1 = p := hleaf_u _ (cyc u ⟨p, hup⟩).2
          ext <;> [exact this; rfl]
        -- Each `gr'` step is either `1` or `3` steps of `gr` (detouring via `(u, p) → (p, u)`).
        have hlift1 : ∀ d : G'.Dart, ∃ s : ℕ, gr^[s] (embD d) = embD (gr' d) := fun d => by
          dsimp only [gr', embD, cyc', Equiv.coe_fn_mk]
          by_cases h1 : (cyc d.fst.1 ⟨d.snd.1, d.adj⟩).1 = u
          · have hadj1 : G.Adj d.fst.1 u := (show ∀ z, _ = z → G.Adj d.fst.1 z from
              by rintro _ rfl; exact (cyc d.fst.1 ⟨d.snd.1, d.adj⟩).2) u h1
            have hdp : d.fst.1 = p := hleaf_u _ hadj1.symm
            refine ⟨3, ?_⟩
            have hs1 : gr ⟨(d.fst.1, d.snd.1), d.adj⟩ = ⟨(u, p), hup⟩ := by
              ext <;> [exact h1; exact hdp]
            have hs3 : gr ⟨(p, u), hup.symm⟩ =
                ⟨((cyc d.fst.1 (cyc d.fst.1 ⟨d.snd.1, d.adj⟩)).1, d.fst.1),
                  (cyc d.fst.1 (cyc d.fst.1 ⟨d.snd.1, d.adj⟩)).2.symm⟩ := by
              exact SimpleGraph.Dart.ext _ _ (Prod.ext
                ((show ∀ (x : V) (hx : x = p) (w : {z : V // G.Adj x z}), w.1 = u →
                    (cyc p ⟨u, hup.symm⟩).1 = (cyc x w).1 from by
                  rintro _ rfl ⟨_, _⟩ rfl; rfl) d.fst.1 hdp _ h1) hdp.symm)
            change gr (gr (gr _)) = _; rw [hs1, hgr_u, hs3]
            exact SimpleGraph.Dart.ext _ _ (Prod.ext
              (by split_ifs with h' <;> [rfl; exact absurd h1 h']) rfl)
          · exact ⟨1, by
              change gr _ = _; dsimp only [gr]
              exact SimpleGraph.Dart.ext _ _ (Prod.ext
                (by split_ifs with h' <;> [exact absurd h' h1; rfl]) rfl)⟩
        have hlift : ∀ d₁' d₂' : G'.Dart, ∃ s : ℕ, gr^[s] (embD d₁') = embD d₂' := by
          intro d₁' d₂'
          rcases ih V' G' hG' hV'_card cyc' hcyc'_tr d₁' d₂' with ⟨k, rfl⟩
          induction k generalizing d₁' with
          | zero => exact ⟨0, rfl⟩
          | succ k ihk =>
            rcases hlift1 d₁' with ⟨s₁, hs₁⟩
            rcases ihk (gr' d₁') with ⟨s₂, hs₂⟩
            exact ⟨s₂ + s₁, by rw [Function.iterate_add_apply, hs₁, hs₂,
              Function.iterate_succ_apply]⟩
        have hto_emb : ∀ d : G.Dart, ∃ (s : ℕ) (d' : G'.Dart), gr^[s] d = embD d' := fun d => by
          by_cases h1 : d.fst = u
          · have h2 : d.snd = p := hleaf_u _ (h1 ▸ d.adj)
            have hd : d = ⟨(u, p), hup⟩ := by ext <;> [exact h1; exact h2]
            have h3 := hcyc_pu_ne
            exact ⟨2, ⟨(⟨(cyc p ⟨u, hup.symm⟩).1, h3⟩, ⟨p, hp_ne_u⟩),
              (cyc p ⟨u, hup.symm⟩).2.symm⟩, by
              change gr (gr d) = _; rw [hd, hgr_u]⟩
          · by_cases h2 : d.snd = u
            · have h1p : d.fst = p := hleaf_u _ (h2 ▸ d.adj.symm)
              have hd : d = ⟨(p, u), hup.symm⟩ := by ext <;> [exact h1p; exact h2]
              exact ⟨1, ⟨(⟨(cyc p ⟨u, hup.symm⟩).1, hcyc_pu_ne⟩, ⟨p, hp_ne_u⟩),
                (cyc p ⟨u, hup.symm⟩).2.symm⟩, by rw [Function.iterate_one, hd]⟩
            · exact ⟨0, ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩, rfl⟩
        have hfrom_emb : ∀ d : G.Dart, ∃ (d' : G'.Dart) (s : ℕ), gr^[s] (embD d') = d := fun d => by
          let q0 := (cyc p).symm ⟨u, hup.symm⟩
          have hq0_ne : q0.1 ≠ u := fun he => by
            have := congrArg (cyc p) (Subtype.ext he : q0 = ⟨u, hup.symm⟩)
            rw [Equiv.apply_symm_apply] at this
            exact hcyc_pu_ne (congrArg Subtype.val this).symm
          let dp : G'.Dart := ⟨(⟨p, hp_ne_u⟩, ⟨q0.1, hq0_ne⟩), q0.2⟩
          have hdp1 : gr (embD dp) = ⟨(u, p), hup⟩ := by
            dsimp only [gr, embD, dp, q0]; ext <;> simp
          by_cases h1 : d.fst = u
          · have hd : d = ⟨(u, p), hup⟩ := by
              ext <;> [exact h1; exact hleaf_u _ (h1 ▸ d.adj)]
            exact ⟨dp, 1, by rw [Function.iterate_one, hdp1, hd]⟩
          · by_cases h2 : d.snd = u
            · have hd : d = ⟨(p, u), hup.symm⟩ := by
                ext <;> [exact hleaf_u _ (h2 ▸ d.adj.symm); exact h2]
              exact ⟨dp, 2, by change gr (gr _) = _; rw [hdp1, hgr_u, hd]⟩
            · exact ⟨⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩, 0, rfl⟩
        intro d₁ d₂
        rcases hto_emb d₁ with ⟨s₁, d₁', h1⟩
        rcases hfrom_emb d₂ with ⟨d₂', s₃, h3⟩
        rcases hlift d₁' d₂' with ⟨s₂, h2⟩
        exact ⟨s₃ + (s₂ + s₁), by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, h2, h3]⟩
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  refine ⟨?_, fun d => btColor_adj T (T.nextDart d).adj,
    htrans (Fintype.card T.V) T.V T.tree T.isTree rfl T.cyc T.cyc_transitive⟩
  -- Each edge has exactly `2` darts (`btColor d.fst = false` and `true`).
  let eqD : T.tree.Dart ≃ T.Edge × Bool :=
    { toFun := fun d => (⟨d.edge, d.edge_mem⟩, btColor T d.fst)
      invFun := fun ⟨⟨e, he⟩, b⟩ => by
        let v := e.out.1; let w := e.out.2
        have heq : s(v, w) = e := Quot.out_eq e
        have hadj : T.tree.Adj v w := T.tree.mem_edgeSet.mp (by rwa [heq])
        exact if btColor T v = b then ⟨(v, w), hadj⟩ else ⟨(w, v), hadj.symm⟩
      left_inv := fun d => by
        dsimp only
        have heq : s((Quot.out d.edge).1, (Quot.out d.edge).2) = s(d.fst, d.snd) :=
          Quot.out_eq d.edge
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos (congrArg (btColor T) h1)]; ext <;> [exact h1; exact h2]
        · have hne : btColor T (Quot.out d.edge).1 ≠ btColor T d.fst := by
            rw [h1, btColor_adj T d.adj]; cases btColor T d.fst <;> simp
          rw [if_neg hne]; ext <;> [exact h2; exact h1]
      right_inv := fun ⟨⟨e, he⟩, b⟩ => by
        dsimp only
        have heq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
        have hadj : T.tree.Adj (Quot.out e).1 (Quot.out e).2 :=
          T.tree.mem_edgeSet.mp (by rwa [heq])
        split_ifs with hb
        · exact Prod.ext (Subtype.ext heq) hb
        · refine Prod.ext (Subtype.ext (Sym2.eq_swap.trans heq)) ?_
          dsimp only; rw [btColor_adj T hadj]
          cases hc : btColor T (Quot.out e).1 <;> cases b <;> simp [hc] at hb ⊢ }
  rw [Fintype.card_congr eqD, Fintype.card_prod, Fintype.card_bool, mul_comm]; rfl

/-- Weighted tree edge-incidence determinant (leaf-stripping induction): for any finite tree `G`
on `V` with `E = G.edgeSet` and vertex weights `w : V → ℤ`,
`det (∑_{v ∈ e₁ ∩ e₂} w v) = ∑ u : V, ∏ v ∈ univ.erase u, w v`.
Specializing `w vStar = m` and `w v = 1` (`v ≠ vStar`) on a Brauer tree `T` yields
`det C_B = m * T.numEdges + 1` (since `|V| = T.numEdges + 1`). -/
private lemma sym2_mk_out {α : Type*} (e : Sym2 α) : s((Quot.out e).1, (Quot.out e).2) = e :=
  Quot.out_eq e

private lemma weighted_tree_cartan_det :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → Fintype.card V = n → ∀ w : V → ℤ,
        (Matrix.of fun e₁ e₂ : G.edgeSet =>
          ∑ v : V, if v ∈ e₁.1 ∧ v ∈ e₂.1 then w v else 0).det =
        ∑ u : V, ∏ v ∈ Finset.univ.erase u, w v := by
  intro n; induction n with
  | zero =>
    intro V _ _ G _ hG hn _
    rcases hG.connected.nonempty with ⟨v⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
  | succ n ih =>
    intro V _ _ G _ hG hn w
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hnpos
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hemp : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
        have hqo : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
        have he' : s((Quot.out e).1, (Quot.out e).2) ∈ G.edgeSet := hqo.symm ▸ he
        have := G.mem_edgeSet.mp he'
        exact G.ne_of_adj this (hsub.elim _ _)⟩
      rcases hG.connected.nonempty with ⟨v₀⟩
      rw [Matrix.det_isEmpty, Finset.sum_eq_single v₀ (fun u _ hu => absurd (hsub.elim u v₀) hu)
        (fun h => absurd (Finset.mem_univ _) h),
        show Finset.univ.erase v₀ = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
          (Finset.mem_erase.mp hu).1 (hsub.elim u v₀), Finset.prod_empty]
    · -- Find a leaf `u` (endpoint of a maximum-length simple path) with unique neighbor `p`.
      have hcard2 : 2 ≤ Fintype.card V := by omega
      have hleaf : ∃ u p : V, G.Adj u p ∧ ∀ q, G.Adj u q → q = p := by
        have _ : Nonempty V := hG.connected.nonempty
        let pLen : V × V → ℕ := fun ab => (Classical.choose (treePathU hG ab.1 ab.2)).1.length
        rcases Finset.exists_mem_eq_sup'
          (Finset.univ_nonempty : (Finset.univ : Finset (V × V)).Nonempty)
          pLen with ⟨ab, _, hmax⟩
        set P := (Classical.choose (treePathU hG ab.1 ab.2))
        have hPpos : 0 < P.1.length := by
          rcases Fintype.exists_pair_of_one_lt_card (α := V) (by omega) with ⟨x, y, hxy⟩
          have hxy_pos : 0 < (Classical.choose (treePathU hG x y)).1.length := by
            by_contra h0
            exact hxy (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
          have hle : (Classical.choose (treePathU hG x y)).1.length ≤ P.1.length := by
            change pLen (x, y) ≤ pLen ab; rw [← hmax]
            exact Finset.le_sup' pLen (Finset.mem_univ (x, y))
          omega
        rcases ab with ⟨a₀, b₀⟩
        have hPeq : P = Classical.choose (treePathU hG a₀ b₀) := rfl
        have hPw_len : 0 < P.1.length := hPpos
        have hlen_eq : (Classical.choose (treePathU hG a₀ b₀)).1.length = pLen (a₀, b₀) := rfl
        rcases hP : Classical.choose (treePathU hG a₀ b₀) with ⟨Pw, hPpath⟩
        change 0 < (Classical.choose (treePathU hG a₀ b₀)).1.length at hPw_len
        rw [hP] at hPw_len hlen_eq
        cases Pw with
        | nil => simp at hPw_len
        | cons hadj Q =>
          rename_i p
          refine ⟨a₀, p, hadj, fun q hq => ?_⟩
          by_contra hqp
          have hnot : q ∉ (SimpleGraph.Walk.cons hadj Q).support := fun hmem => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with hqa | hmemQ
            · exact G.loopless.irrefl a₀ (hqa ▸ hq)
            · have hQnd : Q.IsPath := hPpath.of_cons
              let Q1 := Q.takeUntil q hmemQ
              have hQ1 : Q1.IsPath := hQnd.takeUntil hmemQ
              let hp1 : G.Path a₀ q := ⟨SimpleGraph.Walk.cons hadj Q1,
                SimpleGraph.Walk.IsPath.cons hQ1 fun h0 =>
                  ((SimpleGraph.Walk.cons_isPath_iff hadj Q).mp hPpath).2
                    (walkTakeSub Q hmemQ h0)⟩
              let hp2 : G.Path a₀ q := ⟨SimpleGraph.Walk.cons hq SimpleGraph.Walk.nil,
                SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [G.ne_of_adj hq])⟩
              have heq : hp1 = hp2 := (treePathU hG a₀ q).unique trivial trivial
              have := congrArg (fun r : G.Path a₀ q => r.1.getVert 1) heq
              have hq0 : Q1.getVert 0 = p := SimpleGraph.Walk.getVert_zero Q1
              dsimp [hp1, hp2] at this; exact hqp (this.symm.trans hq0)
          let P' : G.Path q b₀ := ⟨SimpleGraph.Walk.cons hq.symm (SimpleGraph.Walk.cons hadj Q),
            SimpleGraph.Walk.IsPath.cons hPpath hnot⟩
          have huniq := (Classical.choose_spec (treePathU hG q b₀)).2 P' trivial
          have hle : P'.1.length ≤ (SimpleGraph.Walk.cons hadj Q).length := by
            have hP'eq : P'.1.length = pLen (q, b₀) := by dsimp [pLen]; rw [← huniq]
            rw [hP'eq, hlen_eq, ← hmax]
            exact Finset.le_sup' pLen (Finset.mem_univ (q, b₀))
          simp [P'] at hle
      rcases hleaf with ⟨u, p, hup, hup_uniq⟩
      have hup_ne : u ≠ p := G.ne_of_adj hup
      let V' := {v : V // v ≠ u}
      let G' : SimpleGraph V' := G.comap Subtype.val
      have _ : Nonempty V' := ⟨⟨p, (G.ne_of_adj hup).symm⟩⟩
      have hG' : G'.IsTree := by
        refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩, fun _ w hw =>
          let homG : G' →g G := ⟨Subtype.val, fun h => h⟩
          hG.isAcyclic (w.map homG) (hw.map (f := homG) Subtype.val_injective)⟩
        rcases treePathU hG x y with ⟨⟨pw, hpw⟩, _⟩
        have hnu : u ∉ pw.support := fun hmu => by
          let hpre := pw.takeUntil u hmu; let hsuf := pw.dropUntil u hmu
          have hsp : pw = hpre.append hsuf := (SimpleGraph.Walk.take_spec pw hmu).symm
          have hnd : pw.support.Nodup := hpw.support_nodup
          rw [hsp, SimpleGraph.Walk.support_append] at hnd
          cases h1' : hpre.reverse with
          | nil => exact hx (SimpleGraph.Walk.eq_of_length_eq_zero
              (by simpa using congrArg SimpleGraph.Walk.length h1')).symm
          | cons ha1 r1 =>
            cases h2' : hsuf with
            | nil => exact hy (SimpleGraph.Walk.eq_of_length_eq_zero
                (by simpa using congrArg SimpleGraph.Walk.length h2'))
            | cons ha2 r2 =>
              have he1 := hup_uniq _ ha1; have he2 := hup_uniq _ ha2
              cases he1; cases he2
              have hp1 : p ∈ hpre.support := by
                have hm : p ∈ hpre.reverse.support := by
                  rw [h1', SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
              have hp2 : p ∈ hsuf.support.tail := by
                rw [h2', SimpleGraph.Walk.support_cons, List.tail_cons]
                exact SimpleGraph.Walk.start_mem_support _
              exact (List.nodup_append.mp hnd).2.2 p hp1 p hp2 rfl
        have lift : ∀ {a b : V} (q : G.Walk a b), u ∉ q.support →
            ∀ (ha : a ≠ u) (hb : b ≠ u), Nonempty (G'.Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
          intro a b q; induction q with
          | nil => intro _ ha _; exact ⟨SimpleGraph.Walk.nil⟩
          | cons ha' q' ihq =>
            intro hn ha hb; simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hn
            have hc' : _ ≠ u := fun h => hn.2 (h ▸ q'.start_mem_support)
            rcases ihq hn.2 hc' hb with ⟨wq⟩
            exact ⟨@SimpleGraph.Walk.cons V' G' ⟨_, ha⟩ ⟨_, hc'⟩ ⟨_, hb⟩ ha' wq⟩
        exact lift pw hnu hx hy
      have hcard' : Fintype.card V' = n := by
        have hc1 := Fintype.card_subtype_compl (fun v : V => v = u)
        have hc2 : Fintype.card {v : V // v = u} = 1 := Fintype.card_subtype_eq u
        change Fintype.card V' = Fintype.card V - Fintype.card {v : V // v = u} at hc1
        omega
      -- Biject `G.edgeSet ≃ Option G'.edgeSet` (`none` = leaf edge `s(u, p)`).
      let e₀ : G.edgeSet := ⟨s(u, p), G.mem_edgeSet.mpr hup⟩
      let σ : Option G'.edgeSet ≃ G.edgeSet :=
        { toFun := fun o => match o with
            | none => e₀
            | some ⟨e', he'⟩ => ⟨e'.map Subtype.val, by
                have := G'.mem_edgeSet.mp (Quot.out_eq e' ▸ he')
                rw [← Quot.out_eq e']; exact G.mem_edgeSet.mpr this⟩
          invFun := fun ⟨e, he⟩ =>
            if hu : u ∈ e then none
            else some ⟨s(⟨e.out.1, fun h => hu ((sym2_mk_out e).symm ▸ h ▸ Sym2.mem_mk_left _ _)⟩,
                        ⟨e.out.2, fun h => hu ((sym2_mk_out e).symm ▸ h ▸ Sym2.mem_mk_right _ _)⟩),
              G'.mem_edgeSet.mpr (G.mem_edgeSet.mp ((sym2_mk_out e).symm ▸ he))⟩
          left_inv := fun o => by
            rcases o with _ | ⟨e', he'⟩
            · simp [e₀]
            · have hnu : u ∉ Sym2.map Subtype.val e' := by
                rintro h1; rcases Sym2.mem_map.mp h1 with ⟨z, _, hz⟩; exact z.2 hz
              dsimp only; rw [dif_neg hnu]; congr 1; apply Subtype.ext
              apply Sym2.map.injective Subtype.val_injective
              exact sym2_mk_out (Sym2.map Subtype.val e')
          right_inv := fun ⟨e, he⟩ => by
            dsimp only; split_ifs with hu
            · apply Subtype.ext; dsimp only [e₀]
              rcases Sym2.mem_iff.mp ((sym2_mk_out e).symm ▸ hu) with h1 | h2
              · have hadj := G.mem_edgeSet.mp ((sym2_mk_out e).symm ▸ he)
                have h2p : (Quot.out e).2 = p := hup_uniq _ (h1 ▸ hadj)
                exact (show s(u, p) = s((Quot.out e).1, (Quot.out e).2) by
                  rw [h1, h2p]).trans (sym2_mk_out e)
              · have hadj := (G.mem_edgeSet.mp ((sym2_mk_out e).symm ▸ he)).symm
                have h1p : (Quot.out e).1 = p := hup_uniq _ (h2 ▸ hadj)
                exact (show s(u, p) = s((Quot.out e).1, (Quot.out e).2) by
                  rw [h1p, h2, Sym2.eq_swap]).trans (sym2_mk_out e)
            · apply Subtype.ext; exact sym2_mk_out e }
      let M : Matrix (Option G'.edgeSet) (Option G'.edgeSet) ℤ :=
        Matrix.of fun o₁ o₂ => ∑ v : V, if v ∈ (σ o₁).1 ∧ v ∈ (σ o₂).1 then w v else 0
      rw [← Matrix.det_submatrix_equiv_self σ]
      change M.det = _
      -- Split row `none` as `w u • E_{none, none} + (w p on {none} ∪ {e' ∋ p})`:
      let w' : V' → ℤ := fun v => w v.1
      let w0 : V' → ℤ := fun v => if v.1 = p then 0 else w v.1
      let M' : Matrix G'.edgeSet G'.edgeSet ℤ :=
        Matrix.of fun a b => ∑ v : V', if v ∈ a.1 ∧ v ∈ b.1 then w' v else 0
      let M0 : Matrix G'.edgeSet G'.edgeSet ℤ :=
        Matrix.of fun a b => ∑ v : V', if v ∈ a.1 ∧ v ∈ b.1 then w0 v else 0
      have hM_sub : ∀ a b : G'.edgeSet, M (some a) (some b) = M' a b := fun a b => by
        dsimp only [M, M', w', Matrix.of_apply]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
          if_neg (fun h => by
            rcases Sym2.mem_map.mp h.1 with ⟨z, _, hz⟩; exact z.2 hz), add_zero]
        exact Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v _ => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
          (fun v hv => by
            have hmem : ∀ e' : G'.edgeSet, (v ∈ (σ (some e')).1) ↔
                (⟨v, (Finset.mem_erase.mp hv).1⟩ : V') ∈ e'.1 := fun ⟨e', _⟩ => by
              change v ∈ Sym2.map Subtype.val e' ↔ _; rw [Sym2.mem_map]
              exact ⟨fun ⟨z, hz, he⟩ => by
                have hze : z = ⟨v, (Finset.mem_erase.mp hv).1⟩ := Subtype.ext he
                rwa [← hze], fun h => ⟨_, h, rfl⟩⟩
            simp [hmem a, hmem b])
      have hM_nn : M none none = w u + w p := by
        dsimp only [M, σ, e₀, Matrix.of_apply]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hup_ne.symm, Finset.mem_univ p⟩),
          Finset.sum_eq_zero fun v hv => if_neg fun h => by
            have h1 := (Finset.mem_erase.mp hv).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            rcases Sym2.mem_iff.mp h.1 with rfl | rfl <;> contradiction]
        simp [add_comm]
      have hM_ns : ∀ a : G'.edgeSet, M none (some a) =
          if (⟨p, hup_ne.symm⟩ : V') ∈ a.1 then w p else 0 := fun a => by
        dsimp only [M, Matrix.of_apply]
        have hnu : u ∉ (σ (some a)).1 := fun h1 => by
          rcases Sym2.mem_map.mp h1 with ⟨z, _, hz⟩; exact z.2 hz
        have hp_iff : p ∈ (σ (some a)).1 ↔ (⟨p, hup_ne.symm⟩ : V') ∈ a.1 := by
          change p ∈ Sym2.map Subtype.val a.1 ↔ _; rw [Sym2.mem_map]
          exact ⟨fun ⟨z, hz, he⟩ => by
            have hze : z = ⟨p, hup_ne.symm⟩ := Subtype.ext he
            rwa [← hze], fun h => ⟨_, h, rfl⟩⟩
        rw [Finset.sum_eq_single p (fun v _ hvp => if_neg fun h => by
            rcases Sym2.mem_iff.mp h.1 with rfl | rfl
            · exact hnu h.2
            · exact hvp rfl) (fun h => absurd (Finset.mem_univ p) h)]
        have hpe : p ∈ (σ none).1 := Sym2.mem_mk_right u p
        simp only [hpe, true_and, hp_iff]
      have hM_sn : ∀ a : G'.edgeSet, M (some a) none = M none (some a) := fun a =>
        Finset.sum_congr rfl fun v _ => by
          by_cases h1 : v ∈ (σ (some a)).1 <;> by_cases h2 : v ∈ (σ none).1 <;> simp [h1, h2]
      -- Split row `none` via `Matrix.det_updateRow_add`:
      let r1 : Option G'.edgeSet → ℤ := fun o => if o = none then w u else 0
      let r2 : Option G'.edgeSet → ℤ := fun o => match o with
        | none => w p | some a => if (⟨p, hup_ne.symm⟩ : V') ∈ a.1 then w p else 0
      have hM_upd : M = M.updateRow none (r1 + r2) := by
        ext o₁ o₂; cases o₁ with
        | none =>
          simp only [Matrix.updateRow_self, Pi.add_apply, r1, r2]
          cases o₂ with
          | none => simp [hM_nn]
          | some a => simp [hM_ns a]
        | some a => simp
      let eOpt : Option G'.edgeSet ≃ Unit ⊕ G'.edgeSet := (Equiv.optionEquivSumPUnit _).trans
        (Equiv.sumComm _ _)
      have hd1 : (M.updateRow none r1).det = w u * M'.det := by
        rw [← Matrix.det_submatrix_equiv_self eOpt.symm]
        have hblk : (M.updateRow none r1).submatrix eOpt.symm eOpt.symm =
            Matrix.fromBlocks (Matrix.of fun _ _ : Unit => w u) 0
              (Matrix.of fun a _ => M (some a) none) M' := by
          ext (⟨⟩ | a) (⟨⟩ | b) <;> simp [eOpt, r1, hM_sub]
        rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.of_apply]
      have hd2 : (M.updateRow none r2).det = w p * M0.det := by
        -- Eliminate `w p` from columns `some b` (`p ∈ b`) and rows `some a` (`p ∈ a`).
        let E : Matrix (Unit ⊕ G'.edgeSet) (Unit ⊕ G'.edgeSet) ℤ :=
          Matrix.fromBlocks 1 (Matrix.of fun _ b =>
            if (⟨p, hup_ne.symm⟩ : V') ∈ b.1 then (-1 : ℤ) else 0) 0 1
        have hE : E.det = 1 := by simp [E, Matrix.det_fromBlocks_zero₂₁]
        rw [← Matrix.det_submatrix_equiv_self eOpt.symm]
        have hprod : (M.updateRow none r2).submatrix eOpt.symm eOpt.symm * E =
            Matrix.fromBlocks (Matrix.of fun _ _ : Unit => w p) 0
              (Matrix.of fun a _ => M (some a) none) M0 := by
          ext (⟨⟩ | a) (⟨⟩ | b)
          · simp [E, eOpt, r2, Matrix.mul_apply, Fintype.sum_sum_type]
          · simp only [E, eOpt, r2, Matrix.mul_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
              Matrix.submatrix_apply, Matrix.updateRow_self, Matrix.of_apply, Matrix.one_apply,
              Matrix.zero_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Equiv.symm_trans_apply,
              Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
              Equiv.optionEquivSumPUnit_symm_inr, Equiv.optionEquivSumPUnit_symm_inl,
              mul_ite, mul_one, mul_zero, r2]
            simp only [mul_neg, mul_one]; split_ifs <;> abel
          · simp [E, eOpt, Matrix.mul_apply, Fintype.sum_sum_type]
          · simp only [E, eOpt, Matrix.mul_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
              Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Finset.univ_unique,
              Finset.sum_singleton,
              Equiv.symm_trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
              Sum.swap_inl, Sum.swap_inr,
              Equiv.optionEquivSumPUnit_symm_inr, Equiv.optionEquivSumPUnit_symm_inl,
              Matrix.updateRow_ne (Option.some_ne_none a), hM_sub, hM_sn, hM_ns]
            simp only [M', M0, w', w0, Matrix.of_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [← Finset.sum_erase_add Finset.univ
                (fun v : V' => if v ∈ a.1 ∧ v ∈ b.1 then w v.1 else 0)
                (Finset.mem_univ (⟨p, hup_ne.symm⟩ : V')),
              ← Finset.sum_erase_add Finset.univ
                (fun v : V' => if v ∈ a.1 ∧ v ∈ b.1 then if v.1 = p then 0 else w v.1 else 0)
                (Finset.mem_univ (⟨p, hup_ne.symm⟩ : V'))]
            have hsame : ∑ v ∈ Finset.univ.erase (⟨p, hup_ne.symm⟩ : V'),
                (if v ∈ a.1 ∧ v ∈ b.1 then if v.1 = p then 0 else w v.1 else 0) =
              ∑ v ∈ Finset.univ.erase (⟨p, hup_ne.symm⟩ : V'),
                (if v ∈ a.1 ∧ v ∈ b.1 then w v.1 else 0) :=
              Finset.sum_congr rfl fun v hv => by
                have hne : v.1 ≠ p := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
                simp [hne]
            rw [hsame]
            by_cases hpa : (⟨p, hup_ne.symm⟩ : V') ∈ a.1 <;>
              by_cases hpb : (⟨p, hup_ne.symm⟩ : V') ∈ b.1 <;>
              simp only [hpa, hpb, and_self, and_false, false_and, ↓reduceIte,
                mul_neg, mul_one] <;> abel
        have hd := congrArg Matrix.det hprod
        have h11d : (Matrix.of fun _ _ : PUnit => w p).det = w p := by
          rw [Matrix.det_unique, Matrix.of_apply]
        rwa [Matrix.det_mul, hE, mul_one, Matrix.det_fromBlocks_zero₁₂, h11d] at hd
      rw [hM_upd, Matrix.det_updateRow_add, hd1, hd2, ih V' G' hG' hcard' w',
        ih V' G' hG' hcard' w0]
      -- Simplify `M0.det = ∏_{v ≠ u, p} w v` (only term `v' = p` survives in `w0` sum.).
      have hw0_sum : (∑ v' : V', ∏ x ∈ Finset.univ.erase v', w0 x) =
          ∏ x ∈ Finset.univ.erase (⟨p, hup_ne.symm⟩ : V'), w x.1 := by
        rw [Finset.sum_eq_single (⟨p, hup_ne.symm⟩ : V')
          (fun v' _ hne => Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
            (by simp [w0]))
          (fun h => absurd (Finset.mem_univ _) h)]
        exact Finset.prod_congr rfl fun x hx =>
          if_neg fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hprod_erase : ∀ v' : V', w u * ∏ x ∈ Finset.univ.erase v', w' x =
          ∏ x ∈ Finset.univ.erase v'.1, w x := fun v' => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨v'.2.symm, Finset.mem_univ u⟩)]
        congr 1
        exact Finset.prod_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_erase.mpr ⟨x.2,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),
              Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ => Subtype.ext)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      have hprod_u : w p * ∏ x ∈ Finset.univ.erase (⟨p, hup_ne.symm⟩ : V'), w x.1 =
          ∏ x ∈ Finset.univ.erase u, w x := by
        have := hprod_erase ⟨p, hup_ne.symm⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hup_ne.symm, Finset.mem_univ p⟩)]
        congr 1
        exact Finset.prod_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ => Subtype.ext)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hw0_sum, hprod_u, Finset.mul_sum, Finset.sum_congr rfl fun v' _ => hprod_erase v',
        ← Finset.sum_erase_add Finset.univ (fun x : V => ∏ y ∈ Finset.univ.erase x, w y)
          (Finset.mem_univ u)]
      rw [add_comm (∑ v' : V', _), add_comm (∑ x ∈ Finset.univ.erase u, _)]
      refine congrArg ((∏ x ∈ Finset.univ.erase u, w x) + ·) ?_
      exact Finset.sum_bij (fun (v' : V') _ => v'.1)
        (fun (v' : V') _ => Finset.mem_erase.mpr ⟨v'.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ => Subtype.ext)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)

/-- Corollary: for every Brauer tree `T`, the edge Cartan matrix `C_B(e₁, e₂) = ∑_{v ∈ e₁ ∩ e₂} m_v`
has determinant `T.mult * T.numEdges + 1`. -/
lemma btCartan_det (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    (Matrix.of fun e₁ e₂ : T.Edge =>
      ∑ v : T.V, if v ∈ e₁.1 ∧ v ∈ e₂.1 then (T.vertexMult v : ℤ) else 0).det =
      (T.mult : ℤ) * T.numEdges + 1 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hdet := weighted_tree_cartan_det (Fintype.card T.V) T.V T.tree T.isTree rfl
    (fun v => (T.vertexMult v : ℤ))
  exact hdet.trans (by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ T.vStar)]
  have h1 : (∏ v ∈ Finset.univ.erase T.vStar, (T.vertexMult v : ℤ)) = 1 :=
    Finset.prod_eq_one fun v hv => by simp [BrauerTree.vertexMult, (Finset.mem_erase.mp hv).1]
  have h2 : ∀ u ∈ Finset.univ.erase T.vStar,
      (∏ v ∈ Finset.univ.erase u, (T.vertexMult v : ℤ)) = T.mult := fun u hu => by
    have hus : T.vStar ≠ u := (Finset.mem_erase.mp hu).1.symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hus, Finset.mem_univ _⟩),
      Finset.prod_eq_one fun v hv => by
        simp [BrauerTree.vertexMult, (Finset.mem_erase.mp hv).1],
      mul_one]; simp [BrauerTree.vertexMult]
  have hcard : (Finset.univ.erase T.vStar).card = T.numEdges := by
    have htree := T.isTree.card_edgeFinset
    have hce : T.tree.edgeFinset.card = T.numEdges := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]; rfl
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  rw [Finset.sum_congr rfl h2, Finset.sum_const, hcard, h1]; simp [mul_comm])

/-- Matching stable-tube mesh determinant: for every `e ≥ 1` and `m ≥ 1`,
`det (stableMeshMatrix e (m * e)) = m * e + 1` (by `stableMesh_minor_eq_transfer_det` at `S = ∅`
and conjugacy over `ℤ` of `G_h^e` with the companion `(h + 1)`-cycle `G_h` for `h = m * e`,
since `gcd(e, m * e + 1) = 1`). -/
lemma stableMeshMatrix_det_brauer {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    (stableMeshMatrix e (m * e)).det = (m : ℤ) * e + 1 := by
  let h := m * e
  have hh : 0 < h := Nat.mul_pos hm he
  -- Reduce to `(1 - G^e).det` where `G = sliceTransfer h (fun _ => true)`.
  have hminor := stableMesh_minor_eq_transfer_det (e := e) (h := h) he ∅
  let eqU : {u : Fin e × Fin h // u ∉ (∅ : Finset (Fin e × Fin h))} ≃ Fin e × Fin h :=
    Equiv.subtypeUnivEquiv fun _ => Finset.notMem_empty _
  have hsm : (stableMeshMatrix e h).det =
      ((stableMeshMatrix e h).submatrix
        (Subtype.val : {u // u ∉ (∅ : Finset _)} → _) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self eqU (stableMeshMatrix e h)]; rfl
  let G : Matrix (Fin h) (Fin h) ℤ := sliceTransfer h (fun _ => true)
  have hpow : tubeTransfer e h he ∅ = G ^ e := by
    have step : ∀ k, transferPrefix h (fun t => compSlice (∅ : Finset (Fin e × Fin h))
        ⟨t % e, Nat.mod_lt _ he⟩) k = G ^ k := by
      intro k; induction k with
      | zero => simp [transferPrefix]
      | succ k ih =>
        rw [transferPrefix, ih, pow_succ']; congr 1
        ext a b; dsimp only [G, sliceTransfer]; simp only [Matrix.of_apply]
        have hrs : ∀ r ≤ h, runStart (fun l => if l < h then true else false) r = 0 := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr; unfold runStart
            rw [if_pos (show r < h by omega)]; exact ihr (by omega)
        have hrs' : ∀ r, runStart (fun _ => true) r = 0 := fun r => by
          induction r with | zero => rfl | succ r ihr => unfold runStart; simp [ihr]
        have hcs : compSlice (e := e) (h := h) ∅ ⟨k % e, Nat.mod_lt k he⟩ =
            (fun l => if l < h then true else false) := by
          funext l; simp [compSlice]
        rw [hcs, hrs a.1 (le_of_lt a.2), hrs' a.1]; simp only [a.2, ↓reduceIte]
    exact step e
  -- Conjugate `G` to the permutation action of the `(h + 1)`-cycle `σ(r) = (r + 1) mod (h + 1)`
  -- on the zero-sum hyperplane `{v : Fin (h + 1) → ℤ | ∑ v = 0}`: explicitly, for every `k`
  -- with `Nat.Coprime k (h + 1)`, define `U_k ∈ GL_h(ℤ)` by `B * U_k = P_{σ^k} * B` where
  -- columns of `B` are `e_j - e_{j+1}` (`0 ≤ j < h`), so `G^k = U_k⁻¹ * G * U_k`.
  let n := h + 1
  have hn_def : n = h + 1 := rfl
  have hcop : Nat.Coprime e n := by
    rw [hn_def]; dsimp only [h]
    rcases eq_or_lt_of_le (show 1 ≤ e from he) with rfl | he2
    · exact Nat.coprime_one_left _
    · rw [Nat.Coprime, Nat.gcd_rec, show m * e + 1 = 1 + m * e from add_comm _ _,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he2, Nat.gcd_one_left]
  -- Express `G` in the standard basis `f_j = e_{j+1} - e_0` (`0 ≤ j < h`):
  -- `(σ f_j)_i = δ_{i, j+1} - δ_{i, 0}`: for `j < h - 1`, `σ f_j = f_{j+1} - f_0`;
  -- for `j = h - 1`, `σ f_{h-1} = e_0 - e_1 = -f_0`. Wait: check `G i j`:
  -- `G 0 j = -1` (all `j`), `G (j+1) j = 1` (`j+1 < h`), all other `0` — transpose of above.
  -- Indeed `G.transpose` matches `H 1`:
  -- Check directly: `(σ^k)(e_{j+1} - e_0) = e_{(j+1+k)%n} - e_{k%n} = f_{(j+1+k)%n - 1} - f_{k%n
  -- - 1}`.
  let H : ℕ → Matrix (Fin h) (Fin h) ℤ := fun k => Matrix.of fun i j =>
    (if (i.1 + 1) = (j.1 + 1 + k) % n then 1 else 0) -
    (if (i.1 + 1) = k % n then 1 else 0)
  have hH1 : H 1 = G.transpose := by
    have hrs' : ∀ r, runStart (fun _ => true) r = 0 := fun r => by
      induction r with | zero => rfl | succ r ihr => unfold runStart; simp [ihr]
    ext i j; simp only [H, G, Matrix.transpose_apply, sliceTransfer, Matrix.of_apply,
      hrs']
    have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by dsimp [n]; omega)
    rw [h1]
    by_cases hi0 : i.1 = 0
    · have hne : 1 ≠ (j.1 + 2) % n := by
        by_cases hj : j.1 + 1 < h
        · rw [Nat.mod_eq_of_lt (by dsimp [n]; omega)]; omega
        · rw [show j.1 + 2 = n by have := j.2; dsimp [n]; omega, Nat.mod_self]; omega
      have hj0 : (j.1 ≤ 0) ↔ (j.1 = 0) := by omega
      simp only [hi0, zero_add, hne, ↓reduceIte]
      by_cases h0 : j.1 = 0 <;> simp [h0]
    · have hi1 : i.1 + 1 ≠ 1 := by omega
      have hmod : (i.1 + 1 = (j.1 + 2) % n) ↔ i.1 = j.1 + 1 := by
        by_cases hj : j.1 + 1 < h
        · rw [Nat.mod_eq_of_lt (by dsimp [n]; omega)]; omega
        · rw [show j.1 + 2 = n by have := j.2; dsimp [n]; omega, Nat.mod_self]; omega
      have hj0 : ¬ (i.1 ≤ 0) := by omega
      simp only [hi1, ↓reduceIte, sub_zero, show j.1 + 1 + 1 = j.1 + 2 by omega, hmod]
      by_cases h1 : i.1 = j.1 + 1 <;> simp [h1, hi0]
  -- Exact group homomorphism `H (k₁ + k₂) = H k₁ * H k₂`.
  have hH_mul : ∀ k₁ k₂, H k₁ * H k₂ = H (k₁ + k₂) := fun k₁ k₂ => by
    ext i j; simp only [H, Matrix.mul_apply, Matrix.of_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    have hs : ∀ r < n, (∑ a : Fin h,
        ((if i.1 + 1 = (a.1 + 1 + k₁) % n then (1 : ℤ) else 0) -
         (if i.1 + 1 = k₁ % n then 1 else 0)) * (if a.1 + 1 = r then 1 else 0)) =
        (if i.1 + 1 = (r + k₁) % n then 1 else 0) - (if i.1 + 1 = k₁ % n then 1 else 0) := by
      intro r hr
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
      · rw [Finset.sum_eq_zero fun a _ => by simp, zero_add, sub_self]
      · let a₀ : Fin h := ⟨r - 1, by dsimp [n] at hr; omega⟩
        have ha1 : a₀.1 + 1 = r := Nat.sub_add_cancel hrpos
        rw [Finset.sum_eq_single a₀
          (fun a _ ha => by
            have hne : a.1 + 1 ≠ r := fun h => ha (Fin.ext (by rw [← ha1] at h; omega))
            rw [if_neg hne, mul_zero])
          (fun hn => absurd (Finset.mem_univ _) hn)]
        rw [if_pos ha1, mul_one, ha1]
    have h1 := hs ((j.1 + 1 + k₂) % n) (Nat.mod_lt _ (by dsimp [n]; omega))
    have h2 := hs (k₂ % n) (Nat.mod_lt _ (by dsimp [n]; omega))
    simp only [sub_mul, Finset.sum_sub_distrib] at h1 h2
    have hmod1 : ((j.1 + 1 + k₂) % n + k₁) % n = (j.1 + 1 + (k₁ + k₂)) % n := by
      rw [Nat.mod_add_mod, show j.1 + 1 + k₂ + k₁ = j.1 + 1 + (k₁ + k₂) by omega]
    have hmod2 : (k₂ % n + k₁) % n = (k₁ + k₂) % n := by rw [Nat.mod_add_mod, add_comm]
    rw [hmod1] at h1; rw [hmod2] at h2; linarith
  have hG_pow : ∀ k, G.transpose ^ k = H k := fun k => by
    induction k with
    | zero =>
      ext i j; simp only [pow_zero, H, Matrix.one_apply, Matrix.of_apply, Nat.zero_mod, add_zero,
        Nat.succ_ne_zero, ↓reduceIte, sub_zero,
        Nat.mod_eq_of_lt (show j.1 + 1 < n by have := j.2; dsimp [n]; omega)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (Nat.succ.inj h)))]
    | succ k ih => rw [pow_succ', ih, hH1.symm, hH_mul, add_comm]
  -- Define `Q_c (i, j) := [[i + 1 = (c * (j + 1)) % n]]`: since `gcd(e, n) = 1`, there is `d`
  -- with `(d * e) % n = 1`, giving `Q_d * Q_e = 1` and `Q_e * H 1 = H e * Q_e`.
  let Q : ℕ → Matrix (Fin h) (Fin h) ℤ := fun c =>
    Matrix.of fun i j => if i.1 + 1 = (c * (j.1 + 1)) % n then 1 else 0
  have hQ_mul : ∀ c₁ c₂, Nat.Coprime c₂ n → Q c₁ * Q c₂ = Q (c₁ * c₂) := fun c₁ c₂ hcp => by
    ext i j; simp only [Q, Matrix.mul_apply, Matrix.of_apply]
    have hnz : (c₂ * (j.1 + 1)) % n ≠ 0 := fun h0 => by
      have hdvd : n ∣ j.1 + 1 := hcp.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
      have h1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd; have h2 := j.2; omega
    have hlt : (c₂ * (j.1 + 1)) % n < h + 1 := Nat.mod_lt (c₂ * (j.1 + 1)) (Nat.succ_pos h)
    let a₀ : Fin h := ⟨(c₂ * (j.1 + 1)) % n - 1, by omega⟩
    have ha0 : a₀.1 + 1 = (c₂ * (j.1 + 1)) % n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz)
    rw [Finset.sum_eq_single a₀
      (fun a _ ha => by
        have hne : a.1 + 1 ≠ (c₂ * (j.1 + 1)) % n := fun h =>
          ha (Fin.ext (by rw [← ha0] at h; omega))
        rw [if_neg hne, mul_zero])
      (fun hn => absurd (Finset.mem_univ _) hn)]
    rw [if_pos ha0, mul_one, ha0,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  -- Existence of `d` with `(d * e) % n = 1` (by coprimality `Nat.Coprime e n`):
  have hinv_e : ∃ d : ℕ, (d * e) % n = 1 := by
    have hsurj : Function.Surjective (fun x : Fin n =>
        (⟨(x.1 * e) % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩ : Fin n)) :=
      Finite.surjective_of_injective fun x y hxy => Fin.ext (by
        have hstep : ∀ a b : Fin n, (a.1 * e) % n = (b.1 * e) % n → b.1 ≤ a.1 → a.1 = b.1 :=
          fun a b heq hle => by
            have hdvd : n ∣ (a.1 - b.1) * e := by
              rw [Nat.sub_mul]
              exact (Nat.modEq_iff_dvd'
                (Nat.mul_le_mul_right e hle)).mp (heq.symm : Nat.ModEq n _ _)
            have hd2 : n ∣ a.1 - b.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
            by_cases h0 : a.1 - b.1 = 0
            · omega
            · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd2; have := a.2; omega
        have heq : (x.1 * e) % n = (y.1 * e) % n := congrArg Fin.val hxy
        rcases le_total y.1 x.1 with hle | hle
        · exact hstep x y heq hle
        · exact (hstep y x heq.symm hle).symm)
    rcases hsurj ⟨1, by dsimp [n]; omega⟩ with ⟨d, hd⟩
    exact ⟨d.1, congrArg Fin.val hd⟩
  rcases hinv_e with ⟨d, hde⟩
  have hQdQe : Q d * Q e = 1 := by
    rw [hQ_mul d e hcop]; ext i j
    simp only [Q, Matrix.of_apply, Matrix.one_apply,
      show d * e * (j.1 + 1) % n = j.1 + 1 by
        rw [Nat.mul_mod, hde, one_mul, Nat.mod_mod,
          Nat.mod_eq_of_lt (by have := j.2; dsimp [n]; omega)]]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg fun h => hij (Fin.ext (Nat.succ.inj h))]
  have hQeQd : Q e * Q d = 1 := by
    have hcop_d : Nat.Coprime d n := Nat.coprime_of_dvd' fun p hp hpd hpn => by
      have : p ∣ 1 := by
        rw [← hde]
        exact (Nat.dvd_mod_iff hpn).mpr (dvd_mul_of_dvd_left hpd e)
      exact absurd (Nat.le_of_dvd Nat.one_pos this) (by have := hp.two_le; omega)
    rw [hQ_mul e d hcop_d, mul_comm e d]; ext i j
    simp only [Q, Matrix.of_apply, Matrix.one_apply,
      show d * e * (j.1 + 1) % n = j.1 + 1 by
        rw [Nat.mul_mod, hde, one_mul, Nat.mod_mod,
          Nat.mod_eq_of_lt (by have := j.2; dsimp [n]; omega)]]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg fun h => hij (Fin.ext (Nat.succ.inj h))]
  -- Intertwining `H e * Q e = Q e * H 1`.
  have hinter : H e * Q e = Q e * H 1 := by
    ext i j; simp only [H, Q, Matrix.mul_apply, Matrix.of_apply]
    have hnz : (e * (j.1 + 1)) % n ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd (Nat.succ_pos _)
        (hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
      have := j.2; omega
    have hlt : (e * (j.1 + 1)) % n < h + 1 := Nat.mod_lt (e * (j.1 + 1)) (Nat.succ_pos h)
    let a₀ : Fin h := ⟨(e * (j.1 + 1)) % n - 1, by omega⟩
    have ha0 : a₀.1 + 1 = (e * (j.1 + 1)) % n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz)
    have hLHS : (∑ a : Fin h, ((if i.1 + 1 = (a.1 + 1 + e) % n then (1 : ℤ) else 0) -
        (if i.1 + 1 = e % n then 1 else 0)) *
        (if a.1 + 1 = (e * (j.1 + 1)) % n then 1 else 0)) =
        (if i.1 + 1 = (e * (j.1 + 2)) % n then 1 else 0) -
        (if i.1 + 1 = e % n then 1 else 0) := by
      rw [Finset.sum_eq_single a₀
        (fun a _ ha => by
          have hne : a.1 + 1 ≠ (e * (j.1 + 1)) % n := fun h =>
            ha (Fin.ext (by rw [← ha0] at h; omega))
          rw [if_neg hne, mul_zero])
        (fun hn => absurd (Finset.mem_univ _) hn),
        if_pos ha0, mul_one, ha0,
        Nat.mod_add_mod, show e * (j.1 + 1) + e = e * (j.1 + 2) by ring1]
    have hRHS : (∑ a : Fin h, (if i.1 + 1 = (e * (a.1 + 1)) % n then (1 : ℤ) else 0) *
        ((if a.1 + 1 = (j.1 + 1 + 1) % n then 1 else 0) -
         (if a.1 + 1 = 1 % n then 1 else 0))) =
        (if i.1 + 1 = (e * (j.1 + 2)) % n then 1 else 0) -
        (if i.1 + 1 = e % n then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · by_cases hj : j.1 + 1 < h
        · rw [show j.1 + 1 + 1 = j.1 + 2 by omega,
            Nat.mod_eq_of_lt (show j.1 + 2 < n by dsimp [n]; omega),
            Finset.sum_eq_single ⟨j.1 + 1, hj⟩
              (fun a _ ha => by
                have hne : a.1 + 1 ≠ j.1 + 2 := fun h => ha (Fin.ext (by dsimp; omega))
                rw [if_neg hne, mul_zero])
              (fun hn => absurd (Finset.mem_univ _) hn)]; simp
        · have hjn : j.1 + 2 = n := by have := j.2; dsimp [n]; omega
          rw [show j.1 + 1 + 1 = j.1 + 2 by omega, hjn, Nat.mod_self, Nat.mul_mod_left,
            Finset.sum_eq_zero fun a _ => by simp,
            if_neg (Nat.succ_ne_zero _)]
      · rw [Nat.mod_eq_of_lt (show 1 < n by dsimp [n]; omega),
          Finset.sum_eq_single ⟨0, hh⟩
            (fun a _ ha => by
              have hne : a.1 + 1 ≠ 1 := fun h => ha (Fin.ext (by dsimp; omega))
              rw [if_neg hne, mul_zero])
            (fun hn => absurd (Finset.mem_univ _) hn)]; simp
    exact hLHS.trans hRHS.symm
  -- Hence `1 - G^e = Q e * (1 - G) * Q d`, so `det(1 - G^e) = det(1 - G) = h + 1 = m * e + 1`.
  have hconj : 1 - G.transpose ^ e = Q e * (1 - G.transpose) * Q d := by
    rw [hG_pow e, ← hH1, mul_sub, Matrix.mul_one, sub_mul, ← hinter, mul_assoc, hQeQd,
      Matrix.mul_one]
  have hdetQ : (Q e).det * (Q d).det = 1 := by
    rw [← Matrix.det_mul, hQeQd, Matrix.det_one]
  have hdet1 : (1 - G ^ e).det = (1 - G).det := by
    have ht1 : (1 - G ^ e).transpose = 1 - G.transpose ^ e := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_pow]
    have ht2 : (1 - G).transpose = 1 - G.transpose := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [← Matrix.det_transpose (1 - G ^ e), ht1, hconj, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, hdetQ, one_mul, ← ht2, Matrix.det_transpose]
  have hh1 : 0 < h := Nat.mul_pos hm he
  have hsr : (1 - G).det = (h : ℤ) + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh1) with ⟨k, hk⟩
    have hG_eq : ∀ (q r : ℕ) (_ : q = r + 1) (M : Matrix (Fin q) (Fin q) ℤ),
        (∀ a b : Fin q, M a b = (if b = a then (1 : ℤ) else 0) +
          (if b.1 = 0 then 1 else 0) - (if b.1 = a.1 + 1 then 1 else 0)) →
        M.det = (r : ℤ) + 2 := by
      rintro _ r rfl M hM; convert singleRun_det r using 2; ext a b; exact hM a b
    refine (hG_eq h k hk (1 - G) fun a b => ?_).trans (by rw [hk]; omega)
    have hrs' : ∀ r, runStart (fun _ => true) r = 0 := fun r => by
      induction r with | zero => rfl | succ r ihr => unfold runStart; simp [ihr]
    simp only [Matrix.sub_apply, Matrix.one_apply, G,
      sliceTransfer, Matrix.of_apply, hrs']
    have hb0 : (b.1 ≤ 0) ↔ (b.1 = 0) := by omega
    have hab : (a = b) ↔ (b = a) := eq_comm
    simp only [hab, if_true]
    split_ifs <;> omega
  rw [hsm, hminor, hpow, hdet1, hsr]; dsimp only [h]; omega

/-! ### 7B.2. Explicit basis, symmetric Frobenius trace, and projectives of `B_K(T)` -/

/-- Chosen base dart of a Brauer tree `T`. -/
noncomputable def btBaseDart (T : BrauerTree) : T.tree.Dart :=
  let v := Classical.choose T.hasEdge
  let w := Classical.choose (Classical.choose_spec T.hasEdge)
  let h := Classical.choose_spec (Classical.choose_spec T.hasEdge)
  if btColor T v = false then ⟨(v, w), h⟩ else ⟨(w, v), h.symm⟩

private lemma btBaseDart_col (T : BrauerTree) : btColor T (btBaseDart T).fst = false := by
  dsimp only [btBaseDart]
  split_ifs with hc
  · exact hc
  · have ha := btColor_adj T (Classical.choose_spec (Classical.choose_spec T.hasEdge))
    revert hc ha; generalize btColor T (Classical.choose T.hasEdge) = b
    cases b <;> simp

/-- Starting dart of the `j`-th edge along the Green walk of `T`. -/
noncomputable def btD0s (T : BrauerTree) (j : Fin T.numEdges) : T.tree.Dart :=
  (btGreen T)^[2 * j.1] (btBaseDart T)

lemma btD0s_spec (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    let he : 0 < T.numEdges := (btValency_spec T).1
    (∀ j : Fin T.numEdges, btColor T (btD0s T j).fst = false) ∧
    Function.Injective (btD0s T) ∧
    (∀ d : T.tree.Dart, btColor T d.fst = false → ∃ j : Fin T.numEdges, btD0s T j = d) ∧
    (∀ j : Fin T.numEdges, btGreen T (btGreen T (btD0s T j)) =
      btD0s T ⟨(j.1 + 1) % T.numEdges, Nat.mod_lt _ he⟩) ∧
    (∀ d : T.tree.Dart, ∃ j : Fin T.numEdges, d = btD0s T j ∨ d = (btD0s T j).symm) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  rcases btGreen_single_cycle T with ⟨hcard, hflip, htr⟩
  have he : 0 < T.numEdges := (btValency_spec T).1
  let e := T.numEdges; let g := btGreen T; let d₀ := btBaseDart T
  have hgcol : ∀ k : ℕ, btColor T (g^[k] d₀).fst = (k % 2 == 1) := by
    intro k; induction k with
    | zero => exact btBaseDart_col T
    | succ k ih =>
      rw [Function.iterate_succ_apply', hflip, ih]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
        simp [show (k + 1) % 2 = (k % 2 + 1) % 2 from Nat.add_mod k 1 2, h]
  have hcol : ∀ j : Fin e, btColor T (btD0s T j).fst = false := fun j => by
    simpa [btD0s, Nat.mul_mod_right] using hgcol (2 * j.1)
  let fn : Fin (2 * e) → T.tree.Dart := fun t => g^[t.1] d₀
  have hsurj : Function.Surjective fn := fun d => by
    by_contra hnd
    have hlt : ∀ k : ℕ, ∃ t : Fin (2 * e), g^[k] d₀ = fn t := by
      intro k; induction k with
      | zero => exact ⟨⟨0, by omega⟩, rfl⟩
      | succ k ih =>
        rcases ih with ⟨t, ht⟩
        by_cases ht1 : t.1 + 1 < 2 * e
        · exact ⟨⟨t.1 + 1, ht1⟩, by
            rw [Function.iterate_succ_apply', ht]
            exact (Function.iterate_succ_apply' g t.1 d₀).symm⟩
        · have hte : t.1 + 1 = 2 * e := by omega
          have hns : ¬ Function.Surjective fn := fun hs => by
            rcases hs d with ⟨s, hs'⟩; exact hnd ⟨s, hs'⟩
          have hni : ¬ Function.Injective fn := fun hi =>
            hns ((Fintype.bijective_iff_injective_and_card fn).mpr
              ⟨hi, (Fintype.card_fin _).trans hcard.symm⟩).2
          have hex : ∃ a b : Fin (2 * e), a.1 < b.1 ∧ fn a = fn b := by
            by_contra hno; refine hni fun a b hab => ?_
            rcases lt_trichotomy a.1 b.1 with h | h | h
            · exact False.elim (hno ⟨a, b, h, hab⟩)
            · exact Fin.ext h
            · exact False.elim (hno ⟨b, a, h, hab.symm⟩)
          rcases hex with ⟨a, b, hab, heq⟩
          have hgb : g^[2 * e] d₀ = g^[2 * e - (b.1 - a.1)] d₀ := by
            have hd : 2 * e = (2 * e - b.1) + b.1 := by omega
            have hd2 : 2 * e - (b.1 - a.1) = (2 * e - b.1) + a.1 := by omega
            conv_lhs => rw [hd, Function.iterate_add_apply]
            rw [hd2, Function.iterate_add_apply]; exact congrArg _ heq.symm
          refine ⟨⟨2 * e - (b.1 - a.1), by omega⟩, ?_⟩
          rw [Function.iterate_succ_apply', ht, show g (fn t) = g^[t.1 + 1] d₀ from
            (Function.iterate_succ_apply' g t.1 d₀).symm, hte, hgb]
    rcases htr d₀ d with ⟨k, hk⟩; rcases hlt k with ⟨t, ht⟩; exact hnd ⟨t, ht.symm.trans hk⟩
  have hbij : Function.Bijective fn :=
    (Fintype.bijective_iff_surjective_and_card fn).mpr
      ⟨hsurj, (Fintype.card_fin _).trans hcard.symm⟩
  have hper : g^[2 * e] d₀ = d₀ := by
    rcases hsurj (g^[2 * e] d₀) with ⟨t, ht⟩
    by_cases ht0 : t.1 = 0
    · exact ht.symm.trans (by simp [fn, ht0])
    · have hg_inj : Function.Injective g := fun x y h => by
        have h1 := congrArg (fun z : T.tree.Dart => btPrev T z.symm) h
        dsimp only [g, btGreen] at h1
        rwa [SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm,
          btPrev_next, btPrev_next] at h1
      have ht2 := t.2
      have heq_g : g (fn ⟨t.1 - 1, by omega⟩) = g (fn ⟨2 * e - 1, by omega⟩) := by
        dsimp only [fn]
        rw [← Function.iterate_succ_apply' g, ← Function.iterate_succ_apply' g,
          show (t.1 - 1).succ = t.1 by omega, show (2 * e - 1).succ = 2 * e by omega]
        exact ht
      have hv := congrArg Fin.val (hbij.1 (hg_inj heq_g))
      dsimp only at hv; omega
  have hinj : Function.Injective (btD0s T) := fun j₁ j₂ h =>
    Fin.ext (by
      have hj : fn ⟨2 * j₁.1, by omega⟩ = fn ⟨2 * j₂.1, by omega⟩ := h
      have := congrArg Fin.val (hbij.1 hj); dsimp at this; omega)
  have hcov : ∀ d : T.tree.Dart, btColor T d.fst = false → ∃ j : Fin e, btD0s T j = d :=
    fun d hd => by
      rcases hsurj d with ⟨t, rfl⟩
      have h0 : t.1 % 2 = 0 := by
        have := hgcol t.1; rw [hd] at this
        rcases Nat.mod_two_eq_zero_or_one t.1 with h | h <;> simp [h] at this; exact h
      exact ⟨⟨t.1 / 2, by omega⟩, by dsimp [btD0s, fn]; rw [show 2 * (t.1 / 2) = t.1 by omega]⟩
  have hstep : ∀ j : Fin e, g (g (btD0s T j)) = btD0s T ⟨(j.1 + 1) % e, Nat.mod_lt _ he⟩ :=
    fun j => by
      have : g (g (btD0s T j)) = g^[2 * (j.1 + 1)] d₀ := by
        dsimp [btD0s]; rw [show 2 * (j.1 + 1) = 1 + (1 + 2 * j.1) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply]; rfl
      rw [this]; by_cases hj : j.1 + 1 < e
      · dsimp only [btD0s]; rw [Nat.mod_eq_of_lt hj]
      · have hje : j.1 + 1 = e := by omega
        dsimp only [btD0s]; rw [hje, Nat.mod_self, mul_zero, Function.iterate_zero_apply, hper]
  refine ⟨hcol, hinj, hcov, hstep, fun d => ?_⟩
  cases hc : btColor T d.fst
  · rcases hcov d hc with ⟨j, rfl⟩; exact ⟨j, Or.inl rfl⟩
  · have hs : btColor T d.symm.fst = false := by
      have ha := btColor_adj T d.adj; rw [hc] at ha; exact ha
    rcases hcov d.symm hs with ⟨j, hj⟩
    exact ⟨j, Or.inr (SimpleGraph.Dart.symm_involutive.injective (by simp [hj]))⟩

/-- Equivalence indexing the edges of `T` by `Fin T.numEdges`. -/
noncomputable def btEdgeEquiv (T : BrauerTree) : Fin T.numEdges ≃ T.Edge := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  rcases btD0s_spec T with ⟨hcol, hinj, _, _, hall⟩
  refine Equiv.ofBijective (fun j => ⟨(btD0s T j).edge, (btD0s T j).edge_mem⟩) ⟨fun j₁ j₂ h => ?_,
    ?_⟩
  · have heq := Subtype.ext_iff.mp h
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hinj (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · have hc := btColor_adj T (btD0s T j₂).adj
      rw [← h1, hcol j₁, hcol j₂] at hc; simp at hc
  · rintro ⟨ε, hε⟩
    induction ε using Sym2.ind with | _ v w =>
    rcases hall ⟨(v, w), T.tree.mem_edgeSet.mp hε⟩ with ⟨j, hj | hj⟩
    · exact ⟨j, Subtype.ext (congrArg SimpleGraph.Dart.edge hj).symm⟩
    · exact ⟨j, Subtype.ext ((congrArg SimpleGraph.Dart.edge hj).trans
        (SimpleGraph.Dart.edge_symm _)).symm⟩

/-- Index type for the canonical `K`-basis of `BrauerTreeAlgebra K T`. -/
abbrev BTIdx (T : BrauerTree) : Type :=
  Fin T.numEdges ⊕ (Σ d : T.tree.Dart, Fin (T.valency d.fst - 1)) ⊕ Fin T.numEdges

/-- Quotient map from the free algebra onto `BrauerTreeAlgebra K T`. -/
noncomputable def btMk (K : Type u) [Field K] (T : BrauerTree) :
    FreeAlgebra K (T.Edge ⊕ T.tree.Dart) →ₐ[K] BrauerTreeAlgebra K T :=
  RingQuot.mkAlgHom K (BrauerTreeRel K T)

/-- Primitive idempotent associated with the `j`-th edge of `T`. -/
noncomputable def btE (K : Type u) [Field K] (T : BrauerTree) (j : Fin T.numEdges) :
    BrauerTreeAlgebra K T :=
  btMk K T (FreeAlgebra.ι K (Sum.inl (btEdgeEquiv T j)))

/-- Ribbon successor arrow associated with a dart `d` of `T`. -/
noncomputable def btA (K : Type u) [Field K] (T : BrauerTree) (d : T.tree.Dart) :
    BrauerTreeAlgebra K T :=
  btMk K T (FreeAlgebra.ι K (Sum.inr d))

/-- Length-`k` ribbon-cycle path starting at a dart `d` of `T`. -/
noncomputable def btCyc (K : Type u) [Field K] (T : BrauerTree) (k : ℕ)
    (d : T.tree.Dart) : BrauerTreeAlgebra K T :=
  btMk K T (brauerCyclePath K T k d)

/-- Full-multiplicity socle loop at the `j`-th edge of `T`. -/
noncomputable def btSoc (K : Type u) [Field K] (T : BrauerTree) (j : Fin T.numEdges) :
    BrauerTreeAlgebra K T :=
  btCyc K T (T.valency (btD0s T j).fst) (btD0s T j)

/-- Edge index `Fin T.numEdges` underlying a dart `d` of `T`. -/
noncomputable def btDIdx (T : BrauerTree) (d : T.tree.Dart) : Fin T.numEdges :=
  (btEdgeEquiv T).symm ⟨d.edge, d.edge_mem⟩

private lemma btCyc_zero (K : Type u) [Field K] (T : BrauerTree) (d : T.tree.Dart) :
    btCyc K T 0 d = btE K T (btDIdx T d) := by
  dsimp only [btCyc, brauerCyclePath, btE, btDIdx]; rw [Equiv.apply_symm_apply]

private lemma btCyc_succ (K : Type u) [Field K] (T : BrauerTree) (k : ℕ) (d : T.tree.Dart) :
    btCyc K T (k + 1) d = btA K T d * btCyc K T k (T.nextDart d) :=
  map_mul (btMk K T) _ _

private lemma btCyc_one (K : Type u) [Field K] (T : BrauerTree) (d : T.tree.Dart) :
    btCyc K T 1 d = btA K T d := by
  rw [btCyc_succ, btCyc_zero]; dsimp only [btA, btE, btDIdx]
  rw [Equiv.apply_symm_apply, ← map_mul]
  exact RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_tgt d)

lemma btDIdx_spec (T : BrauerTree) (d : T.tree.Dart) :
    (btDIdx T d.symm = btDIdx T d) ∧
    (∀ j, btDIdx T (btD0s T j) = j) ∧
    (d = btD0s T (btDIdx T d) ∨ d = (btD0s T (btDIdx T d)).symm) ∧
    (btColor T d.fst = false → btD0s T (btDIdx T d) = d) := by
  have h1 : btDIdx T d.symm = btDIdx T d :=
    congrArg (btEdgeEquiv T).symm (Subtype.ext (SimpleGraph.Dart.edge_symm d))
  have h1' : ∀ d' : T.tree.Dart, btDIdx T d'.symm = btDIdx T d' := fun d' =>
    congrArg (btEdgeEquiv T).symm (Subtype.ext (SimpleGraph.Dart.edge_symm d'))
  have h2 : ∀ j, btDIdx T (btD0s T j) = j := fun j => by
    have hej : btEdgeEquiv T j = ⟨(btD0s T j).edge, (btD0s T j).edge_mem⟩ := by
      unfold btEdgeEquiv; generalize btD0s_spec T = sp
      rcases sp with ⟨_, _, _, _, _⟩; rfl
    unfold btDIdx; rw [← hej]; exact (btEdgeEquiv T).symm_apply_apply j
  have h3 : d = btD0s T (btDIdx T d) ∨ d = (btD0s T (btDIdx T d)).symm := by
    rcases (btD0s_spec T).2.2.2.2 d with ⟨j, rfl | rfl⟩
    · rw [h2 j]; exact Or.inl rfl
    · rw [h1', h2 j]; exact Or.inr rfl
  refine ⟨h1, h2, h3, fun hc => ?_⟩
  rcases h3 with h | h
  · exact h.symm
  · have ha := btColor_adj T (btD0s T (btDIdx T d)).adj
    change btColor T (btD0s T (btDIdx T d)).symm.fst = _ at ha
    rw [← h, hc, (btD0s_spec T).1] at ha; simp at ha

lemma btDIdx_symm (T : BrauerTree) (d : T.tree.Dart) :
    btDIdx T d.symm = btDIdx T d := (btDIdx_spec T d).1

lemma btDIdx_d0s (T : BrauerTree) (j : Fin T.numEdges) :
    btDIdx T (btD0s T j) = j := (btDIdx_spec T (btD0s T j)).2.1 j

lemma btRel_basic (K : Type u) [Field K] (T : BrauerTree) :
    (∀ j, btE K T j * btE K T j = btE K T j) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → btE K T j₁ * btE K T j₂ = 0) ∧
    (∑ j : Fin T.numEdges, btE K T j = 1) ∧
    (∀ d, btE K T (btDIdx T d) * btA K T d = btA K T d) ∧
    (∀ d, btA K T d * btE K T (btDIdx T (T.nextDart d)) = btA K T d) ∧
    (∀ j d, j ≠ btDIdx T d → btE K T j * btA K T d = 0) ∧
    (∀ d j, j ≠ btDIdx T (T.nextDart d) → btA K T d * btE K T j = 0) ∧
    (∀ d₁ d₂, d₂ ≠ T.nextDart d₁ → btA K T d₁ * btA K T d₂ = 0) ∧
    (∀ k₁ k₂ d, btCyc K T (k₁ + k₂) d =
      btCyc K T k₁ d * btCyc K T k₂ ((T.nextDart)^[k₁] d)) ∧
    (∀ d, btCyc K T (T.valency d.fst) d = btSoc K T (btDIdx T d)) ∧
    (∀ j d, btA K T d * btSoc K T j = 0 ∧ btSoc K T j * btA K T d = 0) ∧
    (∀ k d, T.valency d.fst < k → btCyc K T k d = 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have mk_eq : ∀ {x y}, BrauerTreeRel K T x y → btMk K T x = btMk K T y :=
    fun h => RingQuot.mkAlgHom_rel K h
  have hidem : ∀ j, btE K T j * btE K T j = btE K T j := fun j => by
    simpa [btE, map_mul] using mk_eq (BrauerTreeRel.idem (btEdgeEquiv T j))
  have horth : ∀ j₁ j₂, j₁ ≠ j₂ → btE K T j₁ * btE K T j₂ = 0 := fun j₁ j₂ h => by
    simpa [btE, map_mul, map_zero] using
      mk_eq (BrauerTreeRel.orth _ _ fun he => h ((btEdgeEquiv T).injective he))
  have hsum : ∑ j : Fin T.numEdges, btE K T j = 1 := by
    have := mk_eq (BrauerTreeRel.sum_one (K := K) (T := T))
    rw [map_sum, map_one] at this; change ∑ e : T.Edge, _ = 1 at this
    rw [← Equiv.sum_comp (btEdgeEquiv T)] at this; exact this
  have hsrc : ∀ d, btE K T (btDIdx T d) * btA K T d = btA K T d := fun d => by
    simpa [btE, btA, btDIdx, map_mul] using mk_eq (BrauerTreeRel.arrow_src d)
  have htgt : ∀ d, btA K T d * btE K T (btDIdx T (T.nextDart d)) = btA K T d := fun d => by
    simpa [btE, btA, btDIdx, map_mul] using mk_eq (BrauerTreeRel.arrow_tgt d)
  have heA : ∀ j d, j ≠ btDIdx T d → btE K T j * btA K T d = 0 := fun j d h => by
    rw [← hsrc d, ← mul_assoc, horth _ _ h, zero_mul]
  have hAe : ∀ d j, j ≠ btDIdx T (T.nextDart d) → btA K T d * btE K T j = 0 := fun d j h => by
    rw [← htgt d, mul_assoc, horth _ _ h.symm, mul_zero]
  have hAA : ∀ d₁ d₂, d₂ ≠ T.nextDart d₁ → btA K T d₁ * btA K T d₂ = 0 := fun d₁ d₂ hne => by
    by_cases hf : d₁.fst = d₂.fst
    · have hni : btDIdx T (T.nextDart d₁) ≠ btDIdx T d₂ := fun he => by
        have h3 := congrArg Subtype.val (congrArg (btEdgeEquiv T) he)
        simp only [btDIdx, Equiv.apply_symm_apply] at h3
        rcases Sym2.eq_iff.mp h3 with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · exact hne (SimpleGraph.Dart.ext _ _ (Prod.ext u1.symm u2.symm))
        · exact T.tree.ne_of_adj d₂.adj (hf.symm.trans u1)
      rw [← htgt d₁, ← hsrc d₂, mul_assoc, ← mul_assoc (btE K T _), horth _ _ hni, zero_mul,
        mul_zero]
    · simpa [btA, map_mul, map_zero] using mk_eq (BrauerTreeRel.cross_zero d₁ d₂ hf)
  have hadd : ∀ k₁ k₂ d, btCyc K T (k₁ + k₂) d =
      btCyc K T k₁ d * btCyc K T k₂ ((T.nextDart)^[k₁] d) := by
    intro k₁; induction k₁ with
    | zero =>
      intro k₂ d; simp only [zero_add, Function.iterate_zero_apply]
      cases k₂ with
      | zero => simp only [btCyc_zero]; exact (hidem (btDIdx T d)).symm
      | succ k₂ => rw [btCyc_zero, btCyc_succ, ← mul_assoc, hsrc d]
    | succ k₁ ih =>
      intro k₂ d
      rw [Nat.succ_add, btCyc_succ, btCyc_succ, ih k₂ (T.nextDart d), mul_assoc,
        Function.iterate_succ_apply]
  have hcyc_eq : ∀ d, btCyc K T (T.valency d.fst) d =
      btCyc K T (T.valency d.symm.fst) d.symm := fun d => mk_eq (BrauerTreeRel.cycle_eq d)
  have hsoc : ∀ d, btCyc K T (T.valency d.fst) d = btSoc K T (btDIdx T d) := fun d => by
    rcases (btDIdx_spec T d).2.2.1 with h | h
    · conv_lhs => rw [h]
      rfl
    · conv_lhs => rw [h]
      rw [hcyc_eq, SimpleGraph.Dart.symm_symm]; rfl
  have hval := btValency_spec T
  have hAsoc : ∀ j d, btA K T d * btSoc K T j = 0 ∧ btSoc K T j * btA K T d = 0 := fun j d => by
    let d₀ := btD0s T j
    have hv0 : 1 ≤ T.valency d₀.fst := (hval.2.1 d₀.fst).2.2
    have hv1 : 1 ≤ T.valency d₀.symm.fst := (hval.2.1 d₀.symm.fst).2.2
    have hsplit : ∀ d' : T.tree.Dart, (hv : 1 ≤ T.valency d'.fst) →
        btCyc K T (T.valency d'.fst) d' =
          btA K T d' * btCyc K T (T.valency d'.fst - 1) (T.nextDart d') ∧
        btCyc K T (T.valency d'.fst) d' =
          btCyc K T (T.valency d'.fst - 1) d' * btA K T (btPrev T d') := fun d' hv => by
      have hl : btCyc K T (T.valency d'.fst) d' =
          btA K T d' * btCyc K T (T.valency d'.fst - 1) (T.nextDart d') := by
        conv_lhs => rw [show T.valency d'.fst = (T.valency d'.fst - 1) + 1 by omega]
        exact btCyc_succ K T _ d'
      have hr : btCyc K T (T.valency d'.fst) d' =
          btCyc K T (T.valency d'.fst - 1) d' * btA K T (btPrev T d') := by
        have h1 : btCyc K T 1 (btPrev T d') = btA K T (btPrev T d') := by
          rw [btCyc_succ, btCyc_zero]
          exact htgt (btPrev T d')
        have hnx : (T.nextDart)^[T.valency d'.fst - 1] d' = btPrev T d' := by
          have := (hval.2.2.2 d').1
          rw [show T.valency d'.fst = 1 + (T.valency d'.fst - 1) by omega,
            Function.iterate_add_apply] at this
          simpa [btPrev_next] using congrArg (btPrev T) this
        conv_lhs => rw [show T.valency d'.fst = (T.valency d'.fst - 1) + 1 by omega]
        rw [hadd, hnx, h1]
      exact ⟨hl, hr⟩
    have hkill : ∀ d' : T.tree.Dart, d.fst ≠ d'.fst →
        btA K T d * btCyc K T (T.valency d'.fst) d' = 0 ∧
        btCyc K T (T.valency d'.fst) d' * btA K T d = 0 := fun d' hne => by
      rcases hsplit d' (hval.2.1 d'.fst).2.2 with ⟨hl, hr⟩
      refine ⟨?_, ?_⟩
      · rw [hl, ← mul_assoc, hAA d d' fun he =>
          hne (congrArg (fun z : T.tree.Dart => z.fst) he).symm, zero_mul]
      · rw [hr, mul_assoc, hAA (btPrev T d') d fun he =>
          hne ((congrArg (fun z : T.tree.Dart => z.fst) he).trans
            (congrArg (fun z : T.tree.Dart => z.fst) (btNext_prev T d'))), mul_zero]
    by_cases hf : d.fst = d₀.fst
    · rw [show btSoc K T j = btCyc K T (T.valency d₀.symm.fst) d₀.symm from hcyc_eq d₀]
      exact hkill d₀.symm fun he => T.tree.ne_of_adj d₀.adj (hf.symm.trans he)
    · exact hkill d₀ hf
  refine ⟨hidem, horth, hsum, hsrc, htgt, heA, hAe, hAA, hadd, hsoc, hAsoc, fun k d hk => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = T.valency d.fst + (r + 1) := ⟨k - T.valency d.fst - 1, by omega⟩
  rw [hadd, hsoc, btCyc_succ]
  rw [← mul_assoc, (hAsoc _ _).2, zero_mul]

/-- Canonical `K`-basis vector of `BrauerTreeAlgebra K T` for a given `BTIdx T`. -/
noncomputable def btBVec (K : Type u) [Field K] (T : BrauerTree) :
    BTIdx T → BrauerTreeAlgebra K T
  | Sum.inl j => btE K T j
  | Sum.inr (Sum.inl ⟨d, k⟩) => btCyc K T (k.1 + 1) d
  | Sum.inr (Sum.inr j) => btSoc K T j

private lemma btBasis_span (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    ⊤ ≤ Submodule.span K (Set.range (btBVec K T)) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  rcases btRel_basic K T with
    ⟨hidem, horth, hsum, hsrc, htgt, heA, hAe, hAA, hadd, hsoc, hAsoc, hgt⟩
  have hval := btValency_spec T
  have hcyc1 : ∀ d, btCyc K T 1 d = btA K T d := fun d => by
    rw [btCyc_succ, btCyc_zero]; exact htgt d
  have hce : ∀ k d j, btE K T j * btCyc K T k d =
      if j = btDIdx T d then btCyc K T k d else 0 := fun k d j => by
    cases k with
    | zero =>
      rw [btCyc_zero]; split_ifs with h
      · subst h; exact hidem _
      · exact horth _ _ h
    | succ k =>
      rw [btCyc_succ, ← mul_assoc]; split_ifs with h
      · subst h; rw [hsrc]
      · rw [heA _ _ h, zero_mul]
  have hec : ∀ k d j, btCyc K T k d * btE K T j =
      if j = btDIdx T ((T.nextDart)^[k] d) then btCyc K T k d else 0 := fun k d j => by
    cases k with
    | zero =>
      rw [btCyc_zero]; split_ifs with h; · (subst h; exact hidem _)
      · exact horth _ _ (Ne.symm h)
    | succ k =>
      rw [hadd k 1 d, hcyc1, mul_assoc]
      split_ifs with h
      · subst h; rw [Function.iterate_succ_apply', htgt]
      · rw [hAe _ _ fun he => h (by rw [Function.iterate_succ_apply']; exact he), mul_zero]
  have hAc : ∀ k d₁ d₂, 1 ≤ k → btA K T d₁ * btCyc K T k d₂ =
      if d₂ = T.nextDart d₁ then btCyc K T (k + 1) d₁ else 0 := fun k d₁ d₂ hk => by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    split_ifs with h
    · subst h; exact (btCyc_succ K T (r + 1) d₁).symm
    · rw [btCyc_succ, ← mul_assoc, hAA _ _ h, zero_mul]
  -- Spanning: `span K (range btBVec)` contains `1` and is closed under left `btE` and `btA`.
  have hsp : ⊤ ≤ Submodule.span K (Set.range (btBVec K T)) := by
    let S := Submodule.span K (Set.range (btBVec K T))
    have hmem : ∀ b, btBVec K T b ∈ S := fun b => Submodule.subset_span ⟨b, rfl⟩
    have hcyc_mem : ∀ k d, btCyc K T k d ∈ S := fun k d => by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [btCyc_zero]; exact hmem (Sum.inl (btDIdx T d))
      · rcases lt_trichotomy k (T.valency d.fst) with hlt | rfl | hgt'
        · simpa [btBVec, show k - 1 + 1 = k by omega] using
            hmem (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩))
        · rw [hsoc]; exact hmem (Sum.inr (Sum.inr _))
        · rw [hgt k d hgt']; exact S.zero_mem
    have h1S : (1 : BrauerTreeAlgebra K T) ∈ S := by
      rw [← hsum]; exact S.sum_mem fun j _ => hmem (Sum.inl j)
    have hE_cl : ∀ j b, btE K T j * btBVec K T b ∈ S := fun j b => by
      rcases b with i | ⟨d, k⟩ | i
      · dsimp [btBVec]; by_cases h : j = i
        · subst h; rw [hidem]; exact hmem (Sum.inl j)
        · rw [horth _ _ h]; exact S.zero_mem
      · dsimp [btBVec]; rw [hce]; split_ifs; exacts [hcyc_mem _ _, S.zero_mem]
      · dsimp [btBVec, btSoc]; rw [hce]; split_ifs; exacts [hcyc_mem _ _, S.zero_mem]
    have hA_cl : ∀ d b, btA K T d * btBVec K T b ∈ S := fun d b => by
      rcases b with i | ⟨d', k⟩ | i
      · dsimp [btBVec]; by_cases h : i = btDIdx T (T.nextDart d)
        · subst h; rw [htgt, ← hcyc1]; exact hcyc_mem 1 d
        · rw [hAe _ _ h]; exact S.zero_mem
      · dsimp [btBVec]; rw [hAc _ _ _ (by omega)]; split_ifs; exacts [hcyc_mem _ _, S.zero_mem]
      · dsimp [btBVec]; rw [(hAsoc i d).1]; exact S.zero_mem
    have hmul_gen : ∀ g : T.Edge ⊕ T.tree.Dart, ∀ y ∈ S,
        btMk K T (FreeAlgebra.ι K g) * y ∈ S := fun g y hy =>
      Submodule.span_induction (fun _ ⟨b, hb⟩ => by
        subst hb; rcases g with ε | d
        · simpa [btE] using hE_cl ((btEdgeEquiv T).symm ε) b
        · exact hA_cl d b) (by simp)
        (fun u v _ _ hu hv => by rw [mul_add]; exact S.add_mem hu hv)
        (fun c u _ hu => by rw [mul_smul_comm]; exact S.smul_mem c hu) hy
    let R : Submodule K (BrauerTreeAlgebra K T) :=
      { carrier := {x | ∀ y ∈ S, x * y ∈ S}
        add_mem' := fun ha hb y hy => by rw [add_mul]; exact S.add_mem (ha y hy) (hb y hy)
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c _ ha y hy => by rw [smul_mul_assoc]; exact S.smul_mem c (ha y hy) }
    have hall : ∀ z, btMk K T z ∈ R :=
      FreeAlgebra.induction K (T.Edge ⊕ T.tree.Dart)
        (fun c y hy => by
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          exact S.smul_mem c hy)
        (fun g => hmul_gen g)
        (fun _ _ ha hb y hy => by rw [map_mul, mul_assoc]; exact ha _ (hb y hy))
        (fun _ _ ha hb => by rw [map_add]; exact R.add_mem ha hb)
    rintro x -; rcases RingQuot.mkAlgHom_surjective K (BrauerTreeRel K T) x with ⟨z, rfl⟩
    have hz1 : btMk K T z * 1 ∈ S := hall z 1 h1S
    rwa [mul_one] at hz1
  exact hsp

lemma btBasis_li_span (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    LinearIndependent K (btBVec K T) ∧
      ⊤ ≤ Submodule.span K (Set.range (btBVec K T)) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  have hsp := btBasis_span K T
  -- Linear independence: explicit left regular `B`-action on `V = BTIdx T → K`.
  let V := BTIdx T → K
  let bIdx : BTIdx T → Fin T.numEdges
    | Sum.inl j => j
    | Sum.inr (Sum.inl ⟨d, _⟩) => btDIdx T d
    | Sum.inr (Sum.inr j) => j
  let eOp : T.Edge → Module.End K V := fun ε =>
    LinearMap.pi fun b => if bIdx b = (btEdgeEquiv T).symm ε then LinearMap.proj b else 0
  let cycVec : ℕ → T.tree.Dart → V := fun k d =>
    if hk0 : k = 0 then Pi.single (Sum.inl (btDIdx T d)) 1
    else if hlt : k < T.valency d.fst then
      Pi.single (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩)) 1
    else if k = T.valency d.fst then Pi.single (Sum.inr (Sum.inr (btDIdx T d))) 1
    else 0
  let aStep : T.tree.Dart → BTIdx T → V
    | d, Sum.inl j => if j = btDIdx T (T.nextDart d) then cycVec 1 d else 0
    | d, Sum.inr (Sum.inl ⟨d', k⟩) => if d' = T.nextDart d then cycVec (k.1 + 2) d else 0
    | _, Sum.inr (Sum.inr _) => 0
  let aOp : T.tree.Dart → Module.End K V := fun d =>
    ∑ b : BTIdx T, (LinearMap.proj b).smulRight (aStep d b)
  have haOp_s : ∀ d b, aOp d (Pi.single b 1) = aStep d b := fun d b => by
    dsimp only [aOp]; rw [LinearMap.sum_apply, Finset.sum_eq_single b
      (fun b' _ hb' => by
        rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hb', zero_smul])
      (fun hn => absurd (Finset.mem_univ b) hn)]
    rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same, one_smul]
  have heOp_s : ∀ ε b, eOp ε (Pi.single b 1) =
      if bIdx b = (btEdgeEquiv T).symm ε then Pi.single b 1 else 0 := fun ε b => by
    ext b'
    have hL : eOp ε (Pi.single b (1 : K)) b' =
        if bIdx b' = (btEdgeEquiv T).symm ε then
          (Pi.single b (1 : K) : V) b' else 0 := by
      dsimp only [eOp]; rw [LinearMap.pi_apply]; split_ifs <;> rfl
    rw [hL]
    by_cases hbb : b' = b
    · subst hbb; split_ifs <;> rfl
    · split_ifs <;> simp [Pi.single_eq_of_ne hbb]
  have heOp_cyc : ∀ ε k d, eOp ε (cycVec k d) =
      if btDIdx T d = (btEdgeEquiv T).symm ε then cycVec k d else 0 := fun ε k d => by
    unfold cycVec
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte, heOp_s, bIdx]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : k < T.valency d.fst
      · simp only [h1, ↓reduceDIte, heOp_s, bIdx]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k = T.valency d.fst
        · simp only [h2, ↓reduceIte, heOp_s, bIdx]
        · simp only [h2, ↓reduceIte, map_zero, ite_self]
  have haOp_cyc : ∀ k d₁ d₂, 1 ≤ k → aOp d₁ (cycVec k d₂) =
      if d₂ = T.nextDart d₁ then cycVec (k + 1) d₁ else 0 := fun k d₁ d₂ hk => by
    have hk0 : k ≠ 0 := by omega
    dsimp only [cycVec]; rw [dif_neg hk0]
    by_cases hlt : k < T.valency d₂.fst
    · rw [dif_pos hlt, haOp_s]; dsimp only [aStep]
      rw [show k - 1 + 2 = k + 1 by omega]
    · rw [dif_neg hlt]; by_cases heq : k = T.valency d₂.fst
      · rw [if_pos heq, haOp_s]; dsimp only [aStep]
        by_cases h : d₂ = T.nextDart d₁
        · rw [if_pos h]; subst h
          have hvf : T.valency (T.nextDart d₁).fst = T.valency d₁.fst := rfl
          have hn1 : ¬ k + 1 < T.valency d₁.fst := by omega
          have hn2 : k + 1 ≠ T.valency d₁.fst := by omega
          change 0 = if hk0 : k + 1 = 0 then _ else if hlt : k + 1 < _ then _ else _
          rw [dif_neg (Nat.succ_ne_zero k), dif_neg hn1, if_neg hn2]
        · rw [if_neg h]
      · rw [if_neg heq, map_zero]
        by_cases h : d₂ = T.nextDart d₁
        · rw [if_pos h]; subst h
          have hvf : T.valency (T.nextDart d₁).fst = T.valency d₁.fst := rfl
          have hn1 : ¬ k + 1 < T.valency d₁.fst := by omega
          have hn2 : k + 1 ≠ T.valency d₁.fst := by omega
          change 0 = if hk0 : k + 1 = 0 then _ else if hlt : k + 1 < _ then _ else _
          rw [dif_neg (Nat.succ_ne_zero k), dif_neg hn1, if_neg hn2]
        · rw [if_neg h]
  let phi : FreeAlgebra K (T.Edge ⊕ T.tree.Dart) →ₐ[K] Module.End K V :=
    FreeAlgebra.lift K (Sum.elim eOp aOp)
  have hbas_ext : ∀ {f g : Module.End K V}, (∀ b, f (Pi.single b 1) = g (Pi.single b 1)) →
      f = g := fun h => LinearMap.ext fun v => by
    rw [show v = ∑ b : BTIdx T, v b • Pi.single b (1 : K) from
      funext fun b => by simp [Pi.single_apply], map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul, h b]
  have hphi_cyc : ∀ k d b, 1 ≤ k → phi (brauerCyclePath K T k d) (Pi.single b 1) =
      match b with
      | Sum.inl j => if j = btDIdx T ((T.nextDart)^[k] d) then cycVec k d else 0
      | Sum.inr (Sum.inl ⟨d', r⟩) =>
        if d' = (T.nextDart)^[k] d then cycVec (k + r.1 + 1) d else 0
      | Sum.inr (Sum.inr _) => 0 := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro d b _
      rw [brauerCyclePath, map_mul, Module.End.mul_apply]
      have hpd : phi (FreeAlgebra.ι K (Sum.inr d)) = aOp d := FreeAlgebra.lift_ι_apply _ _
      rw [hpd]
      cases k with
      | zero =>
        rw [brauerCyclePath, FreeAlgebra.lift_ι_apply]; dsimp only [Sum.elim_inl]
        rw [heOp_s, Function.iterate_one]
        rcases b with j | ⟨d', r⟩ | j <;> dsimp only [bIdx, btDIdx]
        · split_ifs with h <;> simp [haOp_s, aStep, btDIdx, h]
        · by_cases h2 : d' = T.nextDart d
          · subst h2; simp only [↓reduceIte, haOp_s, aStep, zero_add]
            exact congrArg (fun n => cycVec n d) (by omega)
          · rw [if_neg h2]
            by_cases h1 : (btEdgeEquiv T).symm ⟨d'.edge, d'.edge_mem⟩ =
                (btEdgeEquiv T).symm ⟨(T.nextDart d).edge, (T.nextDart d).edge_mem⟩
            · simp only [h1, ↓reduceIte, haOp_s, aStep, h2]
            · simp only [h1, ↓reduceIte, map_zero]
        · split_ifs <;> simp [haOp_s, aStep]
      | succ k =>
        rw [ih (T.nextDart d) b (by omega)]
        have hit : (T.nextDart)^[k + 1] (T.nextDart d) = (T.nextDart)^[k + 1 + 1] d :=
          (Function.iterate_succ_apply T.nextDart (k + 1) d).symm
        rw [hit]
        rcases b with j | ⟨d', r⟩ | j <;> dsimp only
        · by_cases hj : j = btDIdx T ((T.nextDart)^[k + 1 + 1] d)
          · rw [if_pos hj, if_pos hj, haOp_cyc _ _ _ (by omega), if_pos rfl]
          · rw [if_neg hj, if_neg hj, map_zero]
        · by_cases hd' : d' = (T.nextDart)^[k + 1 + 1] d
          · rw [if_pos hd', if_pos hd', haOp_cyc _ _ _ (by omega), if_pos rfl,
              show k + 1 + r.1 + 1 + 1 = k + 1 + 1 + r.1 + 1 by omega]
          · rw [if_neg hd', if_neg hd', map_zero]
        · exact map_zero _
  -- Lift `phi` through `BrauerTreeRel` and evaluate on `u₀ = ∑ j, Pi.single (Sum.inl j) 1`.
  have hrel : ∀ {x y}, BrauerTreeRel K T x y → phi x = phi y := by
    intro x y hr; cases hr with
    | idem ε =>
      exact hbas_ext fun b => by
        simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inl]
        rw [heOp_s]; split_ifs with h <;> simp [heOp_s, h]
    | orth ε₁ ε₂ hne =>
      exact hbas_ext fun b => by
        simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inl,
          map_zero, LinearMap.zero_apply]; rw [heOp_s]; split_ifs with h
        · rw [heOp_s, if_neg fun h' => hne ((btEdgeEquiv T).symm.injective (h'.symm.trans h))]
        · exact map_zero _
    | sum_one =>
      exact hbas_ext fun b => by
        simp only [map_sum, LinearMap.sum_apply]
        simp only [phi, FreeAlgebra.lift_ι_apply, Sum.elim_inl]; dsimp only [BrauerTree.allEdges]
        simp_rw [heOp_s, ← (btEdgeEquiv T).sum_comp]; simp
    | arrow_src d =>
      exact hbas_ext fun b => by
        simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
          Sum.elim_inl, Sum.elim_inr]
        rw [haOp_s]; rcases b with j | ⟨d', r⟩ | j <;> dsimp only [aStep]
        · by_cases hj : j = btDIdx T (T.nextDart d)
          · rw [if_pos hj, heOp_cyc]; exact if_pos rfl
          · rw [if_neg hj]; exact map_zero _
        · by_cases hd' : d' = T.nextDart d
          · rw [if_pos hd', heOp_cyc]; exact if_pos rfl
          · rw [if_neg hd']; exact map_zero _
        · exact map_zero _
    | arrow_tgt d =>
      exact hbas_ext fun b => by
        simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
          Sum.elim_inl, Sum.elim_inr]; rw [heOp_s, haOp_s]
        rcases b with j | ⟨d', r⟩ | j <;> dsimp only [bIdx, aStep]
        · by_cases hj : j = btDIdx T (T.nextDart d)
          · dsimp only [btDIdx] at hj; simp only [btDIdx, hj, ↓reduceIte, haOp_s, aStep]
          · dsimp only [btDIdx] at hj; simp only [btDIdx, hj, ↓reduceIte, map_zero]
        · by_cases h2 : d' = T.nextDart d
          · subst h2; simp only [btDIdx, ↓reduceIte, haOp_s, aStep]
          · rw [if_neg h2]; by_cases h1 : btDIdx T d' = btDIdx T (T.nextDart d)
            · simp only [btDIdx] at h1 ⊢; simp only [h1, ↓reduceIte, haOp_s, aStep, h2]
            · simp only [btDIdx] at h1 ⊢; simp only [h1, ↓reduceIte, map_zero]
        · by_cases hj : j = btDIdx T (T.nextDart d)
          · dsimp only [btDIdx] at hj; simp only [hj, ↓reduceIte, haOp_s, aStep]
          · dsimp only [btDIdx] at hj; simp only [hj, ↓reduceIte, map_zero]
    | cross_zero d₁ d₂ hne =>
      exact hbas_ext fun b => by
        simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inr,
          map_zero, LinearMap.zero_apply]; rw [haOp_s]
        have hnd : d₂ ≠ T.nextDart d₁ := fun h => hne
          (congrArg (fun z : T.tree.Dart => z.fst) h).symm
        rcases b with j | ⟨d', r⟩ | j <;> dsimp only [aStep]
        · by_cases hj : j = btDIdx T (T.nextDart d₂)
          · rw [if_pos hj, haOp_cyc _ _ _ le_rfl, if_neg hnd]
          · rw [if_neg hj]; exact map_zero _
        · by_cases hd' : d' = T.nextDart d₂
          · rw [if_pos hd', haOp_cyc _ _ _ (by omega), if_neg hnd]
          · rw [if_neg hd']; exact map_zero _
        · exact map_zero _
    | cycle_eq d =>
      exact hbas_ext fun b => by
        rw [hphi_cyc _ _ _ (hval.2.1 d.fst).2.2, hphi_cyc _ _ _ (hval.2.1 d.symm.fst).2.2]
        have hv0 := (hval.2.1 d.fst).2.2; have hv1 := (hval.2.1 d.symm.fst).2.2
        rw [(hval.2.2.2 d).1, (hval.2.2.2 d.symm).1, (btDIdx_spec T d).1]
        have hce : ∀ k d₀, T.valency d₀.fst < k → cycVec k d₀ = 0 := fun k d₀ hgt0 => by
          dsimp only [cycVec]
          rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
        rcases b with j | ⟨d', r⟩ | j <;> dsimp only
        · split_ifs with h
          · dsimp only [cycVec]
            rw [dif_neg (by omega), dif_neg (Nat.lt_irrefl _), if_pos rfl,
              dif_neg (by omega), dif_neg (Nat.lt_irrefl _), if_pos rfl, (btDIdx_spec T d).1]
          · rfl
        · rw [hce _ d (by omega), hce _ d.symm (by omega)]; split_ifs <;> rfl
  let psi : BrauerTreeAlgebra K T →ₐ[K] Module.End K V :=
    RingQuot.liftAlgHom K ⟨phi, fun {x y} h => hrel h⟩
  have hpsi_mk : ∀ z, psi (btMk K T z) = phi z := fun z =>
    RingQuot.liftAlgHom_mkAlgHom_apply K phi (fun {x y} h => hrel h) z
  let u₀ : V := ∑ j : Fin T.numEdges, Pi.single (Sum.inl j) 1
  have hpsi_cyc : ∀ k d, psi (btCyc K T k d) u₀ = cycVec k d := fun k d => by
    dsimp only [btCyc]; rw [hpsi_mk]
    cases k with
    | zero =>
      rw [brauerCyclePath, FreeAlgebra.lift_ι_apply]; dsimp only [Sum.elim_inl, u₀]
      simp only [map_sum, heOp_s, bIdx, btDIdx, cycVec, ↓reduceDIte, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    | succ k =>
      simp only [u₀, map_sum, hphi_cyc _ _ _ (Nat.succ_pos k), Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hpsi_b : ∀ b : BTIdx T, psi (btBVec K T b) u₀ = Pi.single b 1 := fun b => by
    rcases b with j | ⟨d, r⟩ | j
    · have h0 := hpsi_cyc 0 (btD0s T j)
      rw [btCyc_zero, (btDIdx_spec T (btD0s T j)).2.1 j] at h0
      refine h0.trans ?_
      dsimp only [cycVec]; rw [dif_pos rfl, (btDIdx_spec T (btD0s T j)).2.1 j]
    · have hr : r.1 + 1 < T.valency d.fst := by
        have := (hval.2.1 d.fst).2.2; have := r.2; omega
      simpa [btBVec, cycVec, hr] using hpsi_cyc (r.1 + 1) d
    · have hv : 0 < T.valency (btD0s T j).fst := (hval.2.1 _).2.2
      simpa [btBVec, btSoc, cycVec, Nat.ne_of_gt hv, (btDIdx_spec T (btD0s T j)).2.1 j] using
        hpsi_cyc (T.valency (btD0s T j).fst) (btD0s T j)
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc b => ?_, hsp⟩
  have h0 := congrFun (congrArg (fun x => psi x u₀) hc) b
  have h1 : (psi (∑ x, c x • btBVec K T x)) u₀ = ∑ x, c x • Pi.single x (1 : K) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hpsi_b]
  have h2 : (∑ x, c x • Pi.single x (1 : K) : V) b = 0 := by
    rw [← h1, hc, map_zero]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single b
    (fun b' _ hb' => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb'), smul_zero])
    (fun hn => absurd (Finset.mem_univ b) hn), Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h2
  exact h2

/-- Canonical `K`-basis of `BrauerTreeAlgebra K T` indexed by `BTIdx T`. -/
noncomputable def btBasis (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    Module.Basis (BTIdx T) K (BrauerTreeAlgebra K T) :=
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  Module.Basis.mk (btBasis_li_span K T).1 (btBasis_li_span K T).2

lemma btBasis_apply (K : Type u) [Field K] (T : BrauerTree) (b : BTIdx T) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    btBasis K T b = btBVec K T b := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  exact Module.Basis.mk_apply (btBasis_li_span K T).1 (btBasis_li_span K T).2 b

lemma btFinrank (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    FiniteDimensional K (BrauerTreeAlgebra K T) ∧
    Module.finrank K (BrauerTreeAlgebra K T) =
      ∑ v : T.V, T.vertexMult v * T.degree v ^ 2 := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let B := btBasis K T
  have hfd : FiniteDimensional K (BrauerTreeAlgebra K T) := Module.Finite.of_basis B
  rw [Module.finrank_eq_card_basis B]
  have hcardD := (btGreen_single_cycle T).1
  have hv1 : ∀ d : T.tree.Dart, 1 ≤ T.valency d.fst := fun d => ((btValency_spec T).2.1 d.fst).2.2
  have hc1 : Fintype.card (BTIdx T) = ∑ d : T.tree.Dart, T.valency d.fst := by
    simp only [BTIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have : (∑ d : T.tree.Dart, (T.valency d.fst - 1)) + Fintype.card T.tree.Dart =
        ∑ d : T.tree.Dart, T.valency d.fst := by
      rw [show Fintype.card T.tree.Dart = ∑ _ : T.tree.Dart, 1 by simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by have := hv1 d; omega
    omega
  let dEq : T.tree.Dart ≃ Σ v : T.V, {w : T.V // T.tree.Adj v w} :=
    { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun ⟨v, ⟨w, h⟩⟩ => ⟨(v, w), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hc2 : (∑ d : T.tree.Dart, T.valency d.fst) =
      ∑ v : T.V, T.vertexMult v * T.degree v ^ 2 := by
    rw [← Equiv.sum_comp dEq.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [dEq, Equiv.coe_fn_symm_mk, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      BrauerTree.valency]
    change T.degree v * (T.vertexMult v * T.degree v) = _; ring1
  exact ⟨hfd, hc1.trans hc2⟩

/-- Canonical symmetric nondegenerate Frobenius trace on `BrauerTreeAlgebra K T` (valid over every
field `K` of arbitrary characteristic): sum of the `e` socle coordinates in `btBasis K T`. -/
noncomputable def btTrace (K : Type u) [Field K] (T : BrauerTree) :
    BrauerTreeAlgebra K T →ₗ[K] K :=
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  ∑ j : Fin T.numEdges, (btBasis K T).coord (Sum.inr (Sum.inr j))

lemma btTrace_spec (K : Type u) [Field K] (T : BrauerTree) :
    (∀ a b : BrauerTreeAlgebra K T, btTrace K T (a * b) = btTrace K T (b * a)) ∧
    (∀ a : BrauerTreeAlgebra K T, a ≠ 0 → ∃ b, btTrace K T (a * b) ≠ 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let B := btBasis K T; let tr := btTrace K T
  rcases btRel_basic K T with
    ⟨hidem, horth, _, hsrc, htgt, heA, hAe, _, hadd, hsoc, hAsoc, hgt⟩
  have hval := btValency_spec T
  have htr_b : ∀ b : BTIdx T, tr (btBVec K T b) =
      match b with | Sum.inr (Sum.inr _) => 1 | _ => 0 := fun b => by
    have hBb : btBVec K T b = B b := (btBasis_apply K T b).symm
    rw [hBb]; simp only [B, tr, btTrace, LinearMap.sum_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    rcases b with j | p | j
    · simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    · simp only [Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have htr_cyc : ∀ k d, tr (btCyc K T k d) = if k = T.valency d.fst then 1 else 0 := fun k d => by
    have hv := (hval.2.1 d.fst).2.2
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [btCyc_zero, if_neg (by omega)]; exact htr_b (Sum.inl (btDIdx T d))
    · rcases lt_trichotomy k (T.valency d.fst) with hlt | rfl | hgt'
      · rw [if_neg (Nat.ne_of_lt hlt)]
        simpa [btBVec, show k - 1 + 1 = k by omega] using
          htr_b (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩))
      · rw [if_pos rfl, hsoc]; exact htr_b (Sum.inr (Sum.inr _))
      · rw [if_neg (Nat.ne_of_gt hgt'), hgt k d hgt', map_zero]
  have hcc : ∀ k₁ k₂ d₁ d₂, 1 ≤ k₁ → 1 ≤ k₂ →
      tr (btCyc K T k₁ d₁ * btCyc K T k₂ d₂) =
        if d₂ = (T.nextDart)^[k₁] d₁ ∧ k₁ + k₂ = T.valency d₁.fst then 1 else 0 :=
    fun k₁ k₂ d₁ d₂ h1 h2 => by
      by_cases hd : d₂ = (T.nextDart)^[k₁] d₁
      · subst hd; rw [← hadd, htr_cyc]; simp
      · have hzero : btCyc K T k₁ d₁ * btCyc K T k₂ d₂ = 0 := by
          obtain ⟨r₁, rfl⟩ : ∃ r, k₁ = r + 1 := ⟨k₁ - 1, by omega⟩
          obtain ⟨r₂, rfl⟩ : ∃ r, k₂ = r + 1 := ⟨k₂ - 1, by omega⟩
          rw [hadd r₁ 1 d₁, btCyc_one K T _,
            btCyc_succ K T r₂ d₂, mul_assoc,
            ← mul_assoc (btA K T _), (btRel_basic K T).2.2.2.2.2.2.2.1 _ _
              (by rwa [← Function.iterate_succ_apply' T.nextDart]), zero_mul, mul_zero]
        rw [hzero, map_zero]; simp [hd]
  have he_soc : ∀ i j, btE K T i * btSoc K T j = if i = j then btSoc K T j else 0 := fun i j => by
    have hv := (hval.2.1 (btD0s T j).fst).2.2
    have hl : btSoc K T j = btA K T (btD0s T j) *
        btCyc K T (T.valency (btD0s T j).fst - 1) (T.nextDart (btD0s T j)) := by
      dsimp only [btSoc]; conv_lhs => rw [show T.valency (btD0s T j).fst =
        (T.valency (btD0s T j).fst - 1) + 1 by omega]
      exact btCyc_succ K T _ _
    have hdj := (btDIdx_spec T (btD0s T j)).2.1 j
    split_ifs with h
    · subst h; have hs0 := hsrc (btD0s T i); rw [hdj] at hs0; rw [hl, ← mul_assoc, hs0]
    · rw [hl, ← mul_assoc, heA _ _ (by rwa [hdj]), zero_mul]
  have hsoc_e : ∀ j i, btSoc K T j * btE K T i = if i = j then btSoc K T j else 0 := fun j i => by
    dsimp [btSoc]; have hv := (hval.2.1 (btD0s T j).fst).2.2
    conv_lhs => rw [show T.valency (btD0s T j).fst = (T.valency (btD0s T j).fst - 1) + 1 by omega]
    rw [hadd, btCyc_one K T _, mul_assoc]
    have hnx : T.nextDart ((T.nextDart)^[T.valency (btD0s T j).fst - 1] (btD0s T j)) = btD0s T j :=
      by rw [← Function.iterate_succ_apply' T.nextDart,
           show (T.valency (btD0s T j).fst - 1).succ = T.valency (btD0s T j).fst by omega]
         exact (hval.2.2.2 _).1
    have hdj := (btDIdx_spec T (btD0s T j)).2.1 j
    split_ifs with h
    · subst h
      have ht0 := htgt ((T.nextDart)^[T.valency (btD0s T i).fst - 1] (btD0s T i))
      rw [hnx, hdj] at ht0
      rw [ht0, ← btCyc_one K T _, ← hadd,
        show T.valency (btD0s T i).fst - 1 + 1 = T.valency (btD0s T i).fst by omega]
    · rw [hAe _ _ (by rwa [hnx, hdj]), mul_zero]
  have hsym_b : ∀ b₁ b₂ : BTIdx T, tr (btBVec K T b₁ * btBVec K T b₂) =
      tr (btBVec K T b₂ * btBVec K T b₁) := fun b₁ b₂ => by
    have he_c : ∀ j (p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1)),
        tr (btE K T j * btCyc K T (p.2.1 + 1) p.1) = 0 ∧
        tr (btCyc K T (p.2.1 + 1) p.1 * btE K T j) = 0 := fun j ⟨d, k⟩ => by
      have hk : k.1 + 1 ≠ T.valency d.fst := by have := (hval.2.1 d.fst).2.2; have := k.2; omega
      refine ⟨?_, ?_⟩
      · dsimp only; rw [btCyc_succ, ← mul_assoc]
        by_cases h : j = btDIdx T d
        · subst h; rw [hsrc, ← btCyc_succ, htr_cyc, if_neg hk]
        · rw [heA _ _ h, zero_mul, map_zero]
      · rw [hadd k.1 1 d, btCyc_one K T _, mul_assoc]
        by_cases h : j = btDIdx T (T.nextDart ((T.nextDart)^[k.1] d))
        · subst h; rw [htgt, ← btCyc_one K T _, ← hadd, htr_cyc, if_neg hk]
        · rw [hAe _ _ h, mul_zero, map_zero]
    have hc_soc : ∀ (p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1)) j,
        btCyc K T (p.2.1 + 1) p.1 * btSoc K T j = 0 ∧
        btSoc K T j * btCyc K T (p.2.1 + 1) p.1 = 0 := fun ⟨d, k⟩ j =>
      ⟨by rw [hadd k.1 1 d, btCyc_one K T _, mul_assoc, (hAsoc j _).1, mul_zero],
       by dsimp only; rw [btCyc_succ, ← mul_assoc, (hAsoc j d).2, zero_mul]⟩
    rcases b₁ with i₁ | p₁ | i₁ <;> rcases b₂ with i₂ | p₂ | i₂ <;> dsimp only [btBVec]
    · by_cases h : i₁ = i₂
      · subst h; rfl
      · rw [horth _ _ h, horth _ _ (Ne.symm h)]
    · rw [(he_c i₁ p₂).1, (he_c i₁ p₂).2]
    · rw [he_soc, hsoc_e]
    · rw [(he_c i₂ p₁).2, (he_c i₂ p₁).1]
    · rcases p₁ with ⟨d₁, k₁⟩; rcases p₂ with ⟨d₂, k₂⟩
      rw [hcc _ _ _ _ (by omega) (by omega), hcc _ _ _ _ (by omega) (by omega)]
      dsimp only; congr 1; refine propext ⟨fun ⟨hd, hk⟩ => ?_, fun ⟨hd, hk⟩ => ?_⟩
      · have hvf : T.valency d₂.fst = T.valency d₁.fst := by
          rw [hd]; exact congrArg T.valency (hval.2.2.1 d₁ _).1
        refine ⟨?_, by omega⟩
        obtain ⟨n₂, hn₂⟩ : ∃ n, k₂.1 = n := ⟨k₂.1, rfl⟩
        rw [hn₂] at hk ⊢; rw [hd, ← Function.iterate_add_apply, add_comm (n₂ + 1), hk]
        exact ((hval.2.2.2 d₁).1).symm
      · have hvf : T.valency d₁.fst = T.valency d₂.fst := by
          rw [hd]; exact congrArg T.valency (hval.2.2.1 d₂ _).1
        refine ⟨?_, by omega⟩
        obtain ⟨n₁, hn₁⟩ : ∃ n, k₁.1 = n := ⟨k₁.1, rfl⟩
        rw [hn₁] at hk ⊢; rw [hd, ← Function.iterate_add_apply, add_comm (n₁ + 1), hk]
        exact ((hval.2.2.2 d₂).1).symm
    · rw [(hc_soc p₁ i₂).1, (hc_soc p₁ i₂).2]
    · rw [hsoc_e, he_soc]
    · rw [(hc_soc p₂ i₁).2, (hc_soc p₂ i₁).1]
    · have hs0 : ∀ a b, btSoc K T a * btSoc K T b = 0 := fun a b => by
        dsimp only [btSoc]
        have hva := (hval.2.1 (btD0s T a).fst).2.2
        conv_lhs => rw [show T.valency (btD0s T a).fst =
          (T.valency (btD0s T a).fst - 1) + 1 by omega, hadd, btCyc_one K T _]
        rw [mul_assoc]; exact (by rw [← btSoc, (hAsoc b _).1, mul_zero])
      rw [hs0, hs0]
  have hBb : ∀ b, B b = btBVec K T b := btBasis_apply K T
  have hsym : ∀ a b, tr (a * b) = tr (b * a) := fun a b => by
    rw [← B.sum_repr a, ← B.sum_repr b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      hBb]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => by rw [hsym_b, mul_comm (B.repr a b₁)]
  let dual : BTIdx T → BTIdx T
    | Sum.inl j => Sum.inr (Sum.inr j)
    | Sum.inr (Sum.inr j) => Sum.inl j
    | Sum.inr (Sum.inl ⟨d, k⟩) => Sum.inr (Sum.inl
      ⟨(T.nextDart)^[k.1 + 1] d,
        ⟨T.valency d.fst - (k.1 + 2), by
          rw [(hval.2.2.1 d _).1]; have := k.2; omega⟩⟩)
  have hdual : ∀ b' b : BTIdx T, tr (btBVec K T b' * btBVec K T (dual b)) =
      if b' = b then 1 else 0 := fun b' b => by
    rcases b with j | ⟨d, k⟩ | j <;> rcases b' with j' | ⟨d', k'⟩ | j' <;>
      dsimp only [dual, btBVec]
    · have hs1 : tr (btSoc K T j) = 1 := htr_b (Sum.inr (Sum.inr j))
      rw [he_soc]; by_cases h : j' = j
      · subst h; simp only [↓reduceIte, hs1]
      · simp only [h, ↓reduceIte, map_zero, Sum.inl.injEq]
    · rw [hadd k'.1 1 d', btCyc_one K T _, mul_assoc, (hAsoc j _).1, mul_zero,
        map_zero]; simp
    · have hv := (hval.2.1 (btD0s T j').fst).2.2
      conv_lhs => rw [btSoc, show T.valency (btD0s T j').fst =
        (T.valency (btD0s T j').fst - 1) + 1 by omega, hadd, btCyc_one K T _, mul_assoc]
      rw [(hAsoc j _).1, mul_zero, map_zero]; simp
    · simp only [reduceCtorEq, ↓reduceIte]; rw [btCyc_succ, ← mul_assoc]
      by_cases h : j' = btDIdx T ((T.nextDart)^[k.1 + 1] d)
      · subst h; rw [hsrc, ← btCyc_succ, htr_cyc, if_neg (by
          rw [(hval.2.2.1 d _).1]; have := k.2; have := (hval.2.1 d.fst).2.2; omega)]
      · rw [heA _ _ h, zero_mul, map_zero]
    · rw [hcc _ _ _ _ (by omega) (by omega)]
      congr 1; refine propext ⟨fun ⟨hd, hk⟩ => ?_, fun h => ?_⟩
      · have hvf : T.valency d'.fst = T.valency d.fst := by
          have := congrArg (fun z : T.tree.Dart => z.fst) hd
          rw [(hval.2.2.1 d _).1, (hval.2.2.1 d' _).1] at this; rw [this.symm]
        have hkk : k'.1 = k.1 := by have := k.2; omega
        have hdd : d' = d := (btNextEquiv T).injective.iterate (k.1 + 1)
          (show (T.nextDart)^[k.1 + 1] d' = (T.nextDart)^[k.1 + 1] d by
            rw [hkk] at hd; exact hd.symm)
        subst hdd; exact congrArg (Sum.inr ∘ Sum.inl) (Sigma.ext rfl (heq_of_eq (Fin.ext hkk)))
      · cases h; exact ⟨rfl, by have := k.2; omega⟩
    · rw [if_neg (by rintro ⟨⟩), btCyc_succ, ← mul_assoc, (hAsoc j' _).2, zero_mul, map_zero]
    · by_cases h : j' = j
      · subst h; rw [hidem, if_neg (by simp)]; exact htr_b (Sum.inl j')
      · rw [horth _ _ h, map_zero]; simp
    · rw [if_neg (by rintro ⟨⟩), hadd k'.1 1 d', btCyc_one K T _, mul_assoc]
      by_cases h : j = btDIdx T (T.nextDart ((T.nextDart)^[k'.1] d'))
      · subst h; rw [htgt, ← btCyc_one K T _, ← hadd, htr_cyc, if_neg (by
          have := k'.2; have := (hval.2.1 d'.fst).2.2; omega)]
      · rw [hAe _ _ h, mul_zero, map_zero]
    · rw [hsoc_e]; by_cases h : j = j'
      · subst h; rw [if_pos rfl, if_pos rfl]; exact htr_b (Sum.inr (Sum.inr j))
      · rw [if_neg h, if_neg (fun hc => h (Sum.inr.inj (Sum.inr.inj hc)).symm), map_zero]
  refine ⟨hsym, fun a ha => ?_⟩
  have hex : ∃ b, B.repr a b ≠ 0 := by
    by_contra h
    apply ha; rw [← B.sum_repr a]
    exact Finset.sum_eq_zero fun b _ => by
      have hb0 : B.repr a b = 0 := Classical.not_not.mp fun hn => h ⟨b, hn⟩
      rw [hb0, zero_smul]
  rcases hex with ⟨b, hb⟩
  refine ⟨btBVec K T (dual b), ?_⟩
  conv_lhs => rw [← B.sum_repr a]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hBb, smul_eq_mul]
  simp only [show tr = btTrace K T from rfl] at hdual
  simpa only [hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using hb

/-- Indecomposable projective left module at the `j`-th edge of `T`. -/
abbrev btProj (K : Type u) [Field K] (T : BrauerTree) (j : Fin T.numEdges) : Type u :=
  leftProjIdeal (BrauerTreeAlgebra K T) (btE K T j)

lemma btBVec_mul_e (K : Type u) [Field K] (T : BrauerTree) (b : BTIdx T)
    (j : Fin T.numEdges) :
    let keep : Prop := match b with
      | Sum.inl i => i = j
      | Sum.inr (Sum.inl ⟨d, k⟩) => btDIdx T ((T.nextDart)^[k.1 + 1] d) = j
      | Sum.inr (Sum.inr i) => i = j
    (keep → btBVec K T b * btE K T j = btBVec K T b) ∧
    (¬ keep → btBVec K T b * btE K T j = 0) := by
  rcases btRel_basic K T with ⟨hidem, horth, _, _, htgt, _, hAe, _, hadd, _, _, _⟩
  have hval := btValency_spec T
  rcases b with i | ⟨d, k⟩ | i <;> dsimp only [btBVec]
  · exact ⟨fun h => h ▸ hidem i, fun h => horth i j h⟩
  · have hc1 : ∀ d', btCyc K T 1 d' = btA K T d' := fun d' => by
      rw [btCyc_succ, btCyc_zero]; exact htgt d'
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      rw [hadd k.1 1 d, hc1, mul_assoc]
    · rw [← h, Function.iterate_succ_apply' T.nextDart, htgt, ← hc1, ← hadd]
    · rw [hAe _ _ (by rw [← Function.iterate_succ_apply' T.nextDart]; exact Ne.symm h), mul_zero]
  · dsimp only [btSoc]
    have hv := (hval.2.1 (btD0s T i).fst).2.2
    have hnx : btDIdx T (T.nextDart ((T.nextDart)^[T.valency (btD0s T i).fst - 1] (btD0s T i))) =
        i := by
      rw [← Function.iterate_succ_apply' T.nextDart,
        show (T.valency (btD0s T i).fst - 1).succ = T.valency (btD0s T i).fst by omega,
        (hval.2.2.2 _).1, (btDIdx_spec T (btD0s T i)).2.1 i]
    have hc1 : ∀ d', btCyc K T 1 d' = btA K T d' := fun d' => by
      rw [btCyc_succ, btCyc_zero]; exact htgt d'
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      (conv_lhs => rw [show T.valency (btD0s T i).fst =
        (T.valency (btD0s T i).fst - 1) + 1 by omega]) <;>
      rw [hadd, hc1, mul_assoc]
    · subst h
      have ht0 := htgt ((T.nextDart)^[T.valency (btD0s T i).fst - 1] (btD0s T i))
      rw [hnx] at ht0
      rw [ht0, ← hc1, ← hadd,
        show T.valency (btD0s T i).fst - 1 + 1 = T.valency (btD0s T i).fst by omega]
    · rw [hAe _ _ (by rw [hnx]; exact Ne.symm h), mul_zero]

lemma btE_mul_bVec (K : Type u) [Field K] (T : BrauerTree) (i : Fin T.numEdges)
    (b : BTIdx T) :
    let keep : Prop := match b with
      | Sum.inl j => i = j
      | Sum.inr (Sum.inl ⟨d, _⟩) => i = btDIdx T d
      | Sum.inr (Sum.inr j) => i = j
    (keep → btE K T i * btBVec K T b = btBVec K T b) ∧
    (¬ keep → btE K T i * btBVec K T b = 0) := by
  rcases btRel_basic K T with ⟨hidem, horth, _, hsrc, _, heA, _, _, _, _, _, _⟩
  have hval := btValency_spec T
  rcases b with j | ⟨d, k⟩ | j <;> dsimp only [btBVec]
  · exact ⟨fun h => h ▸ hidem i, fun h => horth i j h⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      rw [btCyc_succ, ← mul_assoc]
    · rw [h, hsrc]
    · rw [heA _ _ h, zero_mul]
  · have hv := (hval.2.1 (btD0s T j).fst).2.2
    have hdj := (btDIdx_spec T (btD0s T j)).2.1 j
    have hl : btSoc K T j = btA K T (btD0s T j) *
        btCyc K T (T.valency (btD0s T j).fst - 1) (T.nextDart (btD0s T j)) := by
      dsimp only [btSoc]; conv_lhs => rw [show T.valency (btD0s T j).fst =
        (T.valency (btD0s T j).fst - 1) + 1 by omega]
      exact btCyc_succ K T _ _
    exact ⟨fun h => by
        subst h; have hs0 := hsrc (btD0s T i); rw [hdj] at hs0; rw [hl, ← mul_assoc, hs0],
      fun h => by rw [hl, ← mul_assoc, heA _ _ (by rwa [hdj]), zero_mul]⟩

private lemma btProj_rk_cartan (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    (∀ j, Module.finrank K (btProj K T j) =
      T.valency (btD0s T j).fst + T.valency (btD0s T j).symm.fst) ∧
    (∀ i j, Module.finrank K (btProj K T i →ₗ[BrauerTreeAlgebra K T] btProj K T j) =
      ∑ v : T.V, if v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1 then
        T.vertexMult v else 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  let B := btBasis K T
  have hBb : ∀ b, B b = btBVec K T b := btBasis_apply K T
  rcases btRel_basic K T with ⟨hidem, horth, _, _, htgt, _, _, _, hadd, _, hAsoc, hgt⟩
  classical
  have hval := btValency_spec T
  have hmemP : ∀ (j : Fin T.numEdges) (x : Alg),
      x ∈ leftProjIdeal Alg (btE K T j) ↔ x * btE K T j = x :=
    fun j x => ⟨fun ⟨y, hy⟩ => by change y * btE K T j = x at hy; rw [← hy, mul_assoc, hidem],
      fun hx => ⟨x, hx⟩⟩
  have hsub_card : ∀ (P : BTIdx T → Prop) [DecidablePred P] (U : Submodule K Alg),
      (∀ b, P b → B b ∈ U) → (∀ x ∈ U, ∀ b, ¬ P b → B.repr x b = 0) →
      Module.finrank K U = (Finset.univ.filter P).card := fun P _ U hin hout => by
    let bU : Module.Basis {b : BTIdx T // P b} K U :=
      Module.Basis.mk (v := fun s => ⟨B s.1, hin s.1 s.2⟩)
        (Fintype.linearIndependent_iff.mpr fun c hc s => by
          have := congrArg (fun x => B.repr x s.1) (congrArg Subtype.val hc)
          simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Submodule.coe_zero,
            map_sum, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_finsetSum,
            Finsupp.coe_smul, Finsupp.coe_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul, Finsupp.single_apply] at this
          rw [Finset.sum_eq_single s
            (fun t _ ht => by rw [if_neg fun h => ht (Subtype.ext h), mul_zero])
            (fun hn => absurd (Finset.mem_univ s) hn), if_pos rfl, mul_one] at this
          exact this)
        (fun ⟨x, hx⟩ _ => by
          have hsum : x = ∑ s : {b // P b}, B.repr x s.1 • B s.1 := by
            conv_lhs => rw [← B.sum_repr x]
            rw [← Finset.sum_filter_of_ne (p := P) fun b _ h => by
              by_contra hn; exact h (by rw [hout x hx b hn, zero_smul])]
            exact Finset.sum_subtype (Finset.univ.filter P) (fun _ => Finset.mem_filter.trans
              (and_iff_right (Finset.mem_univ _))) (fun b => B.repr x b • B b)
          have : (⟨x, hx⟩ : U) = ∑ s : {b // P b}, B.repr x s.1 • ⟨B s.1, hin s.1 s.2⟩ :=
            Subtype.ext (by simpa using hsum)
          rw [this]; exact Submodule.sum_mem _ fun s _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
    rw [Module.finrank_eq_card_basis bU, Fintype.card_subtype]
  -- 1. `finrank K (btProj j) = val d₀.fst + val d₀.snd`:
  let keepR (j : Fin T.numEdges) : BTIdx T → Prop
    | Sum.inl i => i = j
    | Sum.inr (Sum.inl ⟨d, k⟩) => btDIdx T ((T.nextDart)^[k.1 + 1] d) = j
    | Sum.inr (Sum.inr i) => i = j
  let keepL (i : Fin T.numEdges) : BTIdx T → Prop
    | Sum.inl j => i = j
    | Sum.inr (Sum.inl ⟨d, _⟩) => i = btDIdx T d
    | Sum.inr (Sum.inr j) => i = j
  have hreprR : ∀ j x, x * btE K T j = x → ∀ b, ¬ keepR j b → B.repr x b = 0 :=
    fun j x hx b hnb => by
      have : x = ∑ b' ∈ Finset.univ.filter (keepR j), B.repr x b' • B b' := by
        rw [← hx]; conv_lhs => rw [← B.sum_repr x]
        simp only [Finset.sum_mul, smul_mul_assoc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases hk : keepR j b'
        · rw [if_pos hk, hBb, (btBVec_mul_e K T b' j).1 hk, hx]
        · rw [if_neg hk, hBb, (btBVec_mul_e K T b' j).2 hk, smul_zero]
      have hc := congrArg (fun y => B.repr y b) this
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at hc
      rw [hc, Finset.sum_eq_zero fun b' hb' => by
        rw [if_neg fun (he : b' = b) => hnb (he ▸ (Finset.mem_filter.mp hb').2), mul_zero]]
  have hreprL : ∀ i x, btE K T i * x = x → ∀ b, ¬ keepL i b → B.repr x b = 0 :=
    fun i x hx b hnb => by
      have : x = ∑ b' ∈ Finset.univ.filter (keepL i), B.repr x b' • B b' := by
        rw [← hx]; conv_lhs => rw [← B.sum_repr x]
        simp only [Finset.mul_sum, mul_smul_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b' _ => ?_
        by_cases hk : keepL i b'
        · rw [if_pos hk, hBb, (btE_mul_bVec K T i b').1 hk, hx]
        · rw [if_neg hk, hBb, (btE_mul_bVec K T i b').2 hk, smul_zero]
      have hc := congrArg (fun y => B.repr y b) this
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at hc
      rw [hc, Finset.sum_eq_zero fun b' hb' => by
        rw [if_neg fun (he : b' = b) => hnb (he ▸ (Finset.mem_filter.mp hb').2), mul_zero]]
  have hP_rk : ∀ j, Module.finrank K (btProj K T j) =
      T.valency (btD0s T j).fst + T.valency (btD0s T j).symm.fst := fun j => by
    let d₀ := btD0s T j
    let U : Submodule K Alg := (leftProjIdeal Alg (btE K T j)).restrictScalars K
    have hrk := hsub_card (keepR j) U
      (fun b hb => (hmemP j _).mpr (by rw [hBb]; exact (btBVec_mul_e K T b j).1 hb))
      (fun x hx => hreprR j x ((hmemP j x).mp hx))
    have hfe : Module.finrank K (btProj K T j) = Module.finrank K U := rfl
    rw [hfe, hrk]
    let mid := Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
      btDIdx T ((T.nextDart)^[p.2.1 + 1] p.1) = j
    have hsplit : (Finset.univ.filter (keepR j)).card = 1 + mid.card + 1 := by
      have : (Finset.univ.filter (keepR j)).card =
          (Finset.univ.filter fun i : Fin T.numEdges => i = j).card + mid.card +
          (Finset.univ.filter fun i : Fin T.numEdges => i = j).card := by
        simp only [← Fintype.card_subtype]
        rw [Fintype.card_congr
          { toFun := fun ⟨b, hb⟩ => match b, hb with
              | Sum.inl i, h => Sum.inl (⟨i, h⟩ : {i // i = j})
              | Sum.inr (Sum.inl p), h => Sum.inr (Sum.inl (⟨p, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, h⟩⟩ : {p // p ∈ mid}))
              | Sum.inr (Sum.inr i), h => Sum.inr (Sum.inr (⟨i, h⟩ : {i // i = j}))
            invFun := fun s => match s with
              | Sum.inl ⟨i, h⟩ => ⟨Sum.inl i, h⟩
              | Sum.inr (Sum.inl ⟨p, h⟩) => ⟨Sum.inr (Sum.inl p), (Finset.mem_filter.mp h).2⟩
              | Sum.inr (Sum.inr ⟨i, h⟩) => ⟨Sum.inr (Sum.inr i), h⟩
            left_inv := fun ⟨b, _⟩ => by rcases b with _ | _ | _ <;> rfl
            right_inv := fun s => by rcases s with _ | _ | _ <;> rfl }]
        simp [Fintype.card_sum, add_assoc]
      rw [this]; simp only [Finset.filter_eq', Finset.mem_univ,
        ↓reduceIte, Finset.card_singleton]
    have hmid : mid.card = (T.valency d₀.fst - 1) + (T.valency d₀.symm.fst - 1) := by
      let eqM : Fin (T.valency d₀.fst - 1) ⊕ Fin (T.valency d₀.symm.fst - 1) ≃ {p // p ∈ mid} :=
        { toFun := fun s => match s with
            | Sum.inl k => ⟨⟨(btPrev T)^[k.1 + 1] d₀, ⟨k.1, by
                have hf : ((btPrev T)^[k.1 + 1] d₀).fst = d₀.fst := by
                  have := (hval.2.2.1 ((btPrev T)^[k.1 + 1] d₀) (k.1 + 1)).1
                  have hi : ∀ r d', (T.nextDart)^[r] ((btPrev T)^[r] d') = d' := by
                    intro r; induction r with
                    | zero => intro _; rfl
                    | succ r ih => intro d'; rw [Function.iterate_succ_apply',
                        Function.iterate_succ_apply, ih, btNext_prev]
                  rw [hi] at this; exact this.symm
                rw [hf]; exact k.2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hi : ∀ r d', (T.nextDart)^[r] ((btPrev T)^[r] d') = d' := by
                  intro r; induction r with
                  | zero => intro _; rfl
                  | succ r ih => intro d'; rw [Function.iterate_succ_apply',
                      Function.iterate_succ_apply, ih, btNext_prev]
                dsimp only [d₀]; rw [hi, (btDIdx_spec T d₀).2.1 j]⟩⟩
            | Sum.inr k => ⟨⟨(btPrev T)^[k.1 + 1] d₀.symm, ⟨k.1, by
                have hi : ∀ r d', (T.nextDart)^[r] ((btPrev T)^[r] d') = d' := by
                  intro r; induction r with
                  | zero => intro _; rfl
                  | succ r ih => intro d'; rw [Function.iterate_succ_apply',
                      Function.iterate_succ_apply, ih, btNext_prev]
                have hf := (hval.2.2.1 ((btPrev T)^[k.1 + 1] d₀.symm) (k.1 + 1)).1
                rw [hi] at hf; rw [← hf]; exact k.2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hi : ∀ r d', (T.nextDart)^[r] ((btPrev T)^[r] d') = d' := by
                  intro r; induction r with
                  | zero => intro _; rfl
                  | succ r ih => intro d'; rw [Function.iterate_succ_apply',
                      Function.iterate_succ_apply, ih, btNext_prev]
                dsimp only [d₀]; rw [hi, (btDIdx_spec T d₀).1, (btDIdx_spec T d₀).2.1 j]⟩⟩
          invFun := fun ⟨⟨d, k⟩, hp⟩ => by
            have hj : btDIdx T ((T.nextDart)^[k.1 + 1] d) = j := (Finset.mem_filter.mp hp).2
            have hf := (hval.2.2.1 d (k.1 + 1)).1
            by_cases h0 : (T.nextDart)^[k.1 + 1] d = d₀
            · exact Sum.inl ⟨k.1, by rw [← h0, hf]; exact k.2⟩
            · have h1 : (T.nextDart)^[k.1 + 1] d = d₀.symm := by
                rcases (btDIdx_spec T ((T.nextDart)^[k.1 + 1] d)).2.2.1 with h | h <;>
                  rw [hj] at h; exacts [absurd h h0, h]
              exact Sum.inr ⟨k.1, by rw [← h1, hf]; exact k.2⟩
          left_inv := fun s => by
            have hi : ∀ r d', (T.nextDart)^[r] ((btPrev T)^[r] d') = d' := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r ih => intro d'; rw [Function.iterate_succ_apply',
                  Function.iterate_succ_apply, ih, btNext_prev]
            rcases s with k | k
            · dsimp only; rw [dif_pos (hi (k.1 + 1) d₀)]
            · have hne : d₀.symm ≠ d₀ := fun h =>
                T.tree.ne_of_adj d₀.adj (congrArg (fun z : T.tree.Dart => z.fst) h).symm
              have hne' : ¬ (T.nextDart)^[k.1 + 1] ((btPrev T)^[k.1 + 1] d₀.symm) = d₀ := by
                rw [hi]; exact hne
              dsimp only; rw [dif_neg hne']
          right_inv := fun ⟨⟨d, k⟩, hp⟩ => by
            have hi : ∀ r d', (btPrev T)^[r] ((T.nextDart)^[r] d') = d' := by
              intro r; induction r with
              | zero => intro _; rfl
              | succ r ih => intro d'; rw [Function.iterate_succ_apply,
                  Function.iterate_succ_apply', btPrev_next, ih]
            have hj : btDIdx T ((T.nextDart)^[k.1 + 1] d) = j := (Finset.mem_filter.mp hp).2
            dsimp only; split_ifs with h0
            · have hd0 : (btPrev T)^[k.1 + 1] d₀ = d := by
                have := hi (k.1 + 1) d; rwa [h0] at this
              exact Subtype.ext (Sigma.ext hd0
                ((Fin.heq_ext_iff (by dsimp only; rw [hd0])).mpr rfl))
            · have h1 : (T.nextDart)^[k.1 + 1] d = d₀.symm := by
                rcases (btDIdx_spec T ((T.nextDart)^[k.1 + 1] d)).2.2.1 with h | h <;>
                  rw [hj] at h; exacts [absurd h h0, h]
              have hd1 : (btPrev T)^[k.1 + 1] d₀.symm = d := by
                have := hi (k.1 + 1) d; rwa [h1] at this
              exact Subtype.ext (Sigma.ext hd1
                ((Fin.heq_ext_iff (by dsimp only; rw [hd1])).mpr rfl)) }
      simpa [Fintype.card_sum] using (Fintype.card_congr eqM).symm
    have hv1 : 1 ≤ T.valency d₀.fst := (hval.2.1 d₀.fst).2.2
    have hv2 : 1 ≤ T.valency d₀.symm.fst := (hval.2.1 d₀.symm.fst).2.2
    rw [hsplit, hmid]; dsimp only [d₀] at hv1 hv2 ⊢; omega
  -- Equivalence `(btProj i →ₗ[Alg] btProj j) ≃ₗ[K] {x : Alg // e_i * x = x ∧ x * e_j = x}`:
  let corner (i j : Fin T.numEdges) : Submodule K Alg :=
    { carrier := {x | btE K T i * x = x ∧ x * btE K T j = x}
      add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
      zero_mem' := ⟨mul_zero _, zero_mul _⟩
      smul_mem' := fun c _ hx =>
        ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
  let homCorner (i j : Fin T.numEdges) :
      (btProj K T i →ₗ[Alg] btProj K T j) ≃ₗ[K] corner i j :=
    let ei : btProj K T i := ⟨btE K T i, (hmemP i _).mpr (hidem i)⟩
    { toFun := fun f => ⟨(f ei).1,
        ⟨by have h1 := congrArg Subtype.val (f.map_smul (btE K T i) ei)
            have hei : btE K T i • ei = ei := Subtype.ext (hidem i)
            rw [hei] at h1; exact h1.symm,
         (hmemP j _).mp (f ei).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z =>
        { toFun := fun x => ⟨x.1 * z.1, (hmemP j _).mpr (by rw [mul_assoc, z.2.2])⟩
          map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
          map_smul' := fun a _ => Subtype.ext (mul_assoc a _ _) }
      left_inv := fun f => LinearMap.ext fun x => Subtype.ext (by
        have h1 := congrArg Subtype.val (f.map_smul x.1 ei)
        have hxe : x.1 • ei = x := Subtype.ext ((hmemP i x.1).mp x.2)
        rw [hxe] at h1; exact h1.symm)
      right_inv := fun z => Subtype.ext z.2.1 }
  -- 2. Cartan entry `finrank K Hom_B(P_i, P_j) = ∑_{v ∈ e_i ∩ e_j} m_v`:
  have hhom_rk : ∀ i j, Module.finrank K (btProj K T i →ₗ[Alg] btProj K T j) =
      ∑ v : T.V, if v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1 then
        T.vertexMult v else 0 := fun i j => by
    rw [LinearEquiv.finrank_eq (homCorner i j),
      hsub_card (fun b => keepL i b ∧ keepR j b) (corner i j)
        (fun b ⟨hl, hr⟩ => by
          rw [hBb]; exact ⟨(btE_mul_bVec K T i b).1 hl, (btBVec_mul_e K T b j).1 hr⟩)
        (fun x ⟨hl, hr⟩ b hnb => by
          by_cases h1 : keepL i b
          · exact hreprR j x hr b fun h2 => hnb ⟨h1, h2⟩
          · exact hreprL i x hl b h1)]
    have horb : ∀ (d₁ d₂ : T.tree.Dart), d₁.fst = d₂.fst →
        (Finset.univ.filter fun k : Fin (T.valency d₁.fst - 1) =>
          (T.nextDart)^[k.1 + 1] d₁ = d₂).card =
          T.vertexMult d₁.fst - (if d₁ = d₂ then 1 else 0) := fun d₁ d₂ hf => by
      let v := d₁.fst; let dg := T.degree v; let mv := T.vertexMult v
      have hdg := (hval.2.1 v).2.1; have hmv := (hval.2.1 v).1
      have hadj2 : T.tree.Adj v d₂.snd := by dsimp only [v]; rw [hf]; exact d₂.adj
      rcases T.cyc_transitive v ⟨d₁.snd, d₁.adj⟩ ⟨d₂.snd, hadj2⟩ with ⟨r₀, hr₀⟩
      have hit : ∀ r : ℕ, (T.nextDart)^[r] d₁ =
          ⟨(v, ((T.cyc v ^ r) ⟨d₁.snd, d₁.adj⟩).1), ((T.cyc v ^ r) ⟨d₁.snd, d₁.adj⟩).2⟩ := by
        intro r; induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]; rfl
      let r := r₀ % dg
      have hr_lt : r < dg := Nat.mod_lt _ hdg
      have hr_eq : (T.nextDart)^[r] d₁ = d₂ := by
        have hq : (T.nextDart)^[dg * (r₀ / dg)] d₁ = d₁ :=
          ((hval.2.2.1 d₁ _).2).mpr (dvd_mul_right dg _)
        have h0 : (T.nextDart)^[r₀] d₁ = d₂ := by
          rw [hit r₀, hr₀]; apply SimpleGraph.Dart.ext; exact (Prod.ext hf rfl)
        rwa [show r₀ = r + dg * (r₀ / dg) from (Nat.mod_add_div r₀ dg).symm,
          Function.iterate_add_apply, hq] at h0
      have hiff : ∀ t : ℕ, (T.nextDart)^[t] d₁ = d₂ ↔ t % dg = r := fun t => by
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have : dg ∣ t + dg - r := by
            have he : (T.nextDart)^[r + (t + dg - r)] d₁ = (T.nextDart)^[r] d₁ := by
              rw [show r + (t + dg - r) = t + dg by omega, Function.iterate_add_apply,
                ((hval.2.2.1 d₁ dg).2).mpr dvd_rfl, ht, hr_eq]
            exact ((hval.2.2.1 d₁ _).2).mp
              ((btNextEquiv T).injective.iterate r (by rwa [Function.iterate_add_apply] at he))
          have hrm : (t + dg - r) % dg = 0 := Nat.mod_eq_zero_of_dvd this
          have h1 : t + dg - r + r = t + dg := by omega
          have h2 := congrArg (· % dg) h1
          rw [Nat.add_mod, hrm, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt,
            Nat.add_mod_right] at h2
          exact h2.symm
        · rw [show t = r + dg * (t / dg) by rw [← ht]; exact (Nat.mod_add_div t dg).symm,
            Function.iterate_add_apply, ((hval.2.2.1 d₁ _).2).mpr (dvd_mul_right dg _), hr_eq]
      by_cases h12 : d₁ = d₂
      · subst h12; have hr0 : r = 0 := by
          have := (hiff 0).mp rfl; simpa using this.symm
        rw [if_pos rfl]
        let eq0 : Fin (mv - 1) ≃ {k : Fin (T.valency v - 1) //
            (T.nextDart)^[k.1 + 1] d₁ = d₁} :=
          { toFun := fun q => ⟨⟨(q.1 + 1) * dg - 1, by
              change (q.1 + 1) * dg - 1 < mv * dg - 1
              have hp1 : 1 ≤ (q.1 + 1) * dg := Nat.mul_pos (Nat.succ_pos q.1) hdg
              have hle : (q.1 + 1) * dg + dg ≤ mv * dg := by
                have hq2 : q.1 + 2 ≤ mv := by have := q.2; omega
                calc (q.1 + 1) * dg + dg = (q.1 + 2) * dg := by ring1
                  _ ≤ mv * dg := Nat.mul_le_mul_right dg hq2
              omega⟩, (hiff _).mpr (by
              have hp1 : 1 ≤ (q.1 + 1) * dg := Nat.mul_pos (Nat.succ_pos q.1) hdg
              rw [Nat.sub_add_cancel hp1, hr0, Nat.mul_mod_left])⟩
            invFun := fun ⟨k, hk⟩ => ⟨(k.1 + 1) / dg - 1, by
              rcases Nat.dvd_of_mod_eq_zero (hr0 ▸ (hiff _).mp hk) with ⟨q, hq⟩
              have hq1 : 1 ≤ q := by
                rcases eq_or_ne q 0 with rfl | hq0
                · simp only [mul_zero] at hq; omega
                · omega
              have hqlt : q < mv := by
                have hk2 : k.1 < mv * dg - 1 := k.2
                by_contra hge
                have hmle : mv * dg ≤ dg * q := by
                  rw [mul_comm dg q]; exact Nat.mul_le_mul_right dg (by omega)
                omega
              rw [hq, Nat.mul_div_right q hdg]; omega⟩
            left_inv := fun q => Fin.ext (by
              have hp1 : 1 ≤ (q.1 + 1) * dg := Nat.mul_pos (Nat.succ_pos q.1) hdg
              dsimp only; rw [Nat.sub_add_cancel hp1, Nat.mul_div_left _ hdg]; omega)
            right_inv := fun ⟨k, hk⟩ => Subtype.ext (Fin.ext (by
              dsimp only; rcases Nat.dvd_of_mod_eq_zero (hr0 ▸ (hiff _).mp hk) with ⟨q, hq⟩
              have hq1 : 1 ≤ q := by
                rcases eq_or_ne q 0 with rfl | hq0
                · simp only [mul_zero] at hq; omega
                · omega
              rw [hq, Nat.mul_div_right q hdg, Nat.sub_add_cancel hq1, mul_comm]; omega)) }
        rw [← Fintype.card_subtype, ← Fintype.card_congr eq0, Fintype.card_fin]
      · have hr_pos : 0 < r := by
          rcases eq_or_ne r 0 with h0 | h0
          · exact absurd (by simpa [h0] using hr_eq) h12
          · omega
        rw [if_neg h12, Nat.sub_zero]
        let eq1 : Fin mv ≃ {k : Fin (T.valency v - 1) // (T.nextDart)^[k.1 + 1] d₁ = d₂} :=
          { toFun := fun q => ⟨⟨q.1 * dg + r - 1, by
              change _ < mv * dg - 1
              have : (q.1 + 1) * dg ≤ mv * dg := Nat.mul_le_mul_right dg q.2
              have : q.1 * dg + dg ≤ mv * dg := by linarith
              omega⟩, (hiff _).mpr (by
              rw [show q.1 * dg + r - 1 + 1 = r + dg * q.1 by
                rw [mul_comm]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt])⟩
            invFun := fun ⟨k, hk⟩ => ⟨(k.1 + 1) / dg, by
              have hk2 : k.1 < mv * dg - 1 := k.2
              have : k.1 + 1 < mv * dg := by have := Nat.mul_pos hmv hdg; omega
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            left_inv := fun q => Fin.ext (by
              dsimp; rw [show q.1 * dg + r - 1 + 1 = r + dg * q.1 by rw [mul_comm]; omega,
                Nat.add_mul_div_left _ _ hdg, Nat.div_eq_zero_iff.mpr (Or.inr hr_lt), zero_add])
            right_inv := fun ⟨k, hk⟩ => Subtype.ext (Fin.ext (by
              dsimp; have hm := (hiff _).mp hk
              have := Nat.div_add_mod (k.1 + 1) dg; rw [hm, mul_comm] at this; omega)) }
        rw [← Fintype.card_subtype, ← Fintype.card_congr eq1, Fintype.card_fin]
    let di := btD0s T i; let dj := btD0s T j
    have hmid_c : ∀ d₁ d₂ : T.tree.Dart,
        (Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
          p.1 = d₁ ∧ (T.nextDart)^[p.2.1 + 1] p.1 = d₂).card =
          if d₁.fst = d₂.fst then T.vertexMult d₁.fst - (if d₁ = d₂ then 1 else 0) else 0 :=
      fun d₁ d₂ => by
        by_cases hf : d₁.fst = d₂.fst
        · rw [if_pos hf, ← horb d₁ d₂ hf]
          exact (Finset.card_bij
            (fun (k : Fin (T.valency d₁.fst - 1)) _ =>
              (⟨d₁, k⟩ : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1)))
            (fun k hk => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
            (fun ⟨d, k⟩ h => by
              rcases (Finset.mem_filter.mp h).2 with ⟨rfl, h2⟩
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)).symm
        · rw [if_neg hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨d, k⟩ _ ⟨rfl, h2⟩
          exact hf ((hval.2.2.1 d (k.1 + 1)).1.symm.trans (
            congrArg (fun z : T.tree.Dart => z.fst) h2))
    have hd_iff : ∀ (d : T.tree.Dart) (t : Fin T.numEdges),
        btDIdx T d = t ↔ d = btD0s T t ∨ d = (btD0s T t).symm := fun d t =>
      ⟨fun h => by simpa [h] using (btDIdx_spec T d).2.2.1,
       fun h => by
         rcases h with rfl | rfl
         · exact (btDIdx_spec T (btD0s T t)).2.1 t
         · exact ((btDIdx_spec T (btD0s T t)).1).trans ((btDIdx_spec T (btD0s T t)).2.1 t)⟩
    have hc_col : ∀ d₁ d₂ : T.tree.Dart, d₁.fst = d₂.fst →
        btColor T d₁.fst = btColor T d₂.fst := fun _ _ h => congrArg (btColor T) h
    have hci : btColor T di.fst = false ∧ btColor T di.symm.fst = true :=
      ⟨(btD0s_spec T).1 i, by
        have h0 := btColor_adj T di.adj; have h1 : btColor T di.fst = false := (btD0s_spec T).1 i
        change btColor T di.snd = true; rw [h0, h1]; rfl⟩
    have hcj : btColor T dj.fst = false ∧ btColor T dj.symm.fst = true :=
      ⟨(btD0s_spec T).1 j, by
        have h0 := btColor_adj T dj.adj; have h1 : btColor T dj.fst = false := (btD0s_spec T).1 j
        change btColor T dj.snd = true; rw [h0, h1]; rfl⟩
    let S0 := Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
      p.1 = di ∧ (T.nextDart)^[p.2.1 + 1] p.1 = dj
    let S1 := Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
      p.1 = di.symm ∧ (T.nextDart)^[p.2.1 + 1] p.1 = dj.symm
    have hmid_eq : (Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
        i = btDIdx T p.1 ∧ btDIdx T ((T.nextDart)^[p.2.1 + 1] p.1) = j) = S0 ∪ S1 := by
      ext ⟨d, k⟩
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        @eq_comm _ i, hd_iff]
      have hf := (hval.2.2.1 d (k.1 + 1)).1
      refine ⟨fun ⟨u1, u2⟩ => ?_, fun h => ?_⟩
      · rcases u1 with h1 | h1 <;> rcases u2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exfalso
          have h0 : btColor T ((T.nextDart)^[k.1 + 1] d).fst = btColor T dj.symm.fst :=
            congrArg (fun z : T.tree.Dart => btColor T z.fst) h2
          rw [hf, h1, hci.1, hcj.2] at h0; cases h0
        · exfalso
          have h0 : btColor T ((T.nextDart)^[k.1 + 1] d).fst = btColor T dj.fst :=
            congrArg (fun z : T.tree.Dart => btColor T z.fst) h2
          rw [hf, h1, hci.2, hcj.1] at h0; cases h0
        · exact Or.inr ⟨h1, h2⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h1, Or.inl h2⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun _ h0 h1 => by
      have : di = di.symm := (Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h1).2.1
      exact T.tree.ne_of_adj di.adj (congrArg (fun z : T.tree.Dart => z.fst) this)
    have htot : (Finset.univ.filter fun b : BTIdx T => keepL i b ∧ keepR j b).card =
        (if i = j then 1 else 0) + (S0.card + S1.card) + (if i = j then 1 else 0) := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hmid_eq]
      let Mf := Finset.univ.filter fun p : Σ d : T.tree.Dart, Fin (T.valency d.fst - 1) =>
        i = btDIdx T p.1 ∧ btDIdx T ((T.nextDart)^[p.2.1 + 1] p.1) = j
      let Eij := Finset.univ.filter fun t : Fin T.numEdges => i = t ∧ t = j
      have hEc : Eij.card = if i = j then 1 else 0 := by
        split_ifs with h
        · subst h; rw [show Eij = {i} by ext t; simp [Eij, eq_comm], Finset.card_singleton]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro t _ ⟨rfl, rfl⟩; exact h rfl
      rw [← Fintype.card_coe]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Fintype.card_congr (α := {b : BTIdx T // keepL i b ∧ keepR j b})
        (β := {t // t ∈ Eij} ⊕ {p // p ∈ Mf} ⊕ {t // t ∈ Eij})
        { toFun := fun ⟨b, hb⟩ => match b, hb with
            | Sum.inl t, h => Sum.inl ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            | Sum.inr (Sum.inl p), h =>
              Sum.inr (Sum.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            | Sum.inr (Sum.inr t), h =>
              Sum.inr (Sum.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          invFun := fun s => match s with
            | Sum.inl ⟨t, h⟩ => ⟨Sum.inl t, (Finset.mem_filter.mp h).2⟩
            | Sum.inr (Sum.inl ⟨p, h⟩) => ⟨Sum.inr (Sum.inl p), (Finset.mem_filter.mp h).2⟩
            | Sum.inr (Sum.inr ⟨t, h⟩) => ⟨Sum.inr (Sum.inr t), (Finset.mem_filter.mp h).2⟩
          left_inv := fun ⟨b, _⟩ => by rcases b with _ | _ | _ <;> rfl
          right_inv := fun s => by rcases s with _ | _ | _ <;> rfl }
      have hMc : Mf.card = S0.card + S1.card := by
        dsimp only [Mf]; rw [hmid_eq, Finset.card_union_of_disjoint hdisj]
      rw [this, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
        hEc, hMc]; omega
    rw [htot, hmid_c di dj, hmid_c di.symm dj.symm]
    have hmem_e : ∀ (v : T.V) (t : Fin T.numEdges), v ∈ (btEdgeEquiv T t).1 ↔
        v = (btD0s T t).fst ∨ v = (btD0s T t).symm.fst := fun v t => by
      have he : (btD0s T t).edge = (btEdgeEquiv T t).1 := by
        have h1 : btDIdx T (btD0s T t) = t := (btDIdx_spec T (btD0s T t)).2.1 t
        exact (congrArg Subtype.val ((btEdgeEquiv T).apply_symm_apply _)).symm.trans
          (congrArg (fun s => (btEdgeEquiv T s).1) h1)
      rw [← he]; exact Sym2.mem_iff
    have hne_i : di.fst ≠ di.symm.fst := T.tree.ne_of_adj di.adj
    rw [show (∑ v : T.V, if v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1 then
          T.vertexMult v else 0) =
        (if di.fst ∈ (btEdgeEquiv T j).1 then T.vertexMult di.fst else 0) +
        (if di.symm.fst ∈ (btEdgeEquiv T j).1 then T.vertexMult di.symm.fst else 0) by
      rw [← Finset.sum_filter]
      have : (Finset.univ.filter fun v : T.V =>
          v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1) =
          ({di.fst, di.symm.fst} : Finset T.V).filter (fun v => v ∈ (btEdgeEquiv T j).1) := by
        ext v; simp [hmem_e v i, di]
      rw [this, Finset.filter_insert, Finset.filter_singleton]
      have hs2 : di.symm.fst = di.snd := rfl
      by_cases h1 : di.fst ∈ (btEdgeEquiv T j).1 <;>
        by_cases h2 : di.snd ∈ (btEdgeEquiv T j).1 <;>
        simp [h1, h2]]
    have h0j : di.fst ∈ (btEdgeEquiv T j).1 ↔ di.fst = dj.fst := by
      rw [hmem_e]; refine ⟨fun h => h.resolve_right fun he => ?_, Or.inl⟩
      have h0 : btColor T di.fst = btColor T dj.symm.fst := congrArg (btColor T) he
      rw [hci.1, hcj.2] at h0; cases h0
    have h1j : di.symm.fst ∈ (btEdgeEquiv T j).1 ↔ di.symm.fst = dj.symm.fst := by
      rw [hmem_e]; refine ⟨fun h => h.resolve_left fun he => ?_, Or.inr⟩
      have h0 : btColor T di.symm.fst = btColor T dj.fst := congrArg (btColor T) he
      rw [hci.2, hcj.1] at h0; cases h0
    have h0j' : (if di.fst ∈ (btEdgeEquiv T j).1 then T.vertexMult di.fst else 0) =
        (if di.fst = dj.fst then T.vertexMult di.fst else 0) := if_congr h0j rfl rfl
    have h1j' : (if di.symm.fst ∈ (btEdgeEquiv T j).1 then T.vertexMult di.symm.fst else 0) =
        (if di.symm.fst = dj.symm.fst then T.vertexMult di.symm.fst else 0) :=
      if_congr h1j rfl rfl
    rw [h0j', h1j']
    have hij_d : di = dj ↔ i = j :=
      ⟨fun h => (btD0s_spec T).2.1 h, fun h => congrArg (btD0s T) h⟩
    have hij_s : di.symm = dj.symm ↔ i = j :=
      ⟨fun h => (btD0s_spec T).2.1 (SimpleGraph.Dart.symm_involutive.injective h),
       fun h => congrArg (fun t => (btD0s T t).symm) h⟩
    simp only [hij_d, hij_s]
    have hv_di := (hval.2.1 di.fst).1; have hv_dis := (hval.2.1 di.symm.fst).1
    dsimp only [di, dj] at hv_di hv_dis ⊢
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Nat.sub_zero]; omega
  exact ⟨hP_rk, hhom_rk⟩

set_option maxHeartbeats 800000 in
lemma btProj_spec (K : Type u) [Field K] (T : BrauerTree) :
    let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
    (∀ j, Module.finrank K (btProj K T j) =
      T.valency (btD0s T j).fst + T.valency (btD0s T j).symm.fst) ∧
    (∀ i j, Module.finrank K (btProj K T i →ₗ[BrauerTreeAlgebra K T] btProj K T j) =
      ∑ v : T.V, if v ∈ (btEdgeEquiv T i).1 ∧ v ∈ (btEdgeEquiv T j).1 then
        T.vertexMult v else 0) ∧
    (∀ j, IsSplitLocalAlg K (Module.End (BrauerTreeAlgebra K T) (btProj K T j))) ∧
    (∀ i j, Nonempty (btProj K T i ≃ₗ[BrauerTreeAlgebra K T] btProj K T j) → i = j) ∧
    (∀ (j : Fin T.numEdges) (Y : Type u) [AddCommGroup Y] [Module K Y]
        [Module (BrauerTreeAlgebra K T) Y] [IsScalarTower K (BrauerTreeAlgebra K T) Y]
        [FiniteDimensional K Y] (g : btProj K T j →ₗ[BrauerTreeAlgebra K T] Y),
        (¬ ∃ r : Y →ₗ[BrauerTreeAlgebra K T] btProj K T j, r.comp g = LinearMap.id) →
        g ⟨btSoc K T j, ⟨btSoc K T j,
          (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩ = 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let Alg := BrauerTreeAlgebra K T
  let _ : FiniteDimensional K Alg := (btFinrank K T).1
  let B := btBasis K T
  have hBb : ∀ b, B b = btBVec K T b := btBasis_apply K T
  rcases btRel_basic K T with ⟨hidem, horth, _, _, htgt, _, _, _, hadd, _, hAsoc, hgt⟩
  classical
  have hval := btValency_spec T
  have hmemP : ∀ (j : Fin T.numEdges) (x : Alg),
      x ∈ leftProjIdeal Alg (btE K T j) ↔ x * btE K T j = x :=
    fun j x => ⟨fun ⟨y, hy⟩ => by change y * btE K T j = x at hy; rw [← hy, mul_assoc, hidem],
      fun hx => ⟨x, hx⟩⟩
  rcases btProj_rk_cartan K T with ⟨hP_rk, hhom_rk⟩
  let keepR (j : Fin T.numEdges) : BTIdx T → Prop
    | Sum.inl i => i = j
    | Sum.inr (Sum.inl ⟨d, k⟩) => btDIdx T ((T.nextDart)^[k.1 + 1] d) = j
    | Sum.inr (Sum.inr i) => i = j
  have hreprR : ∀ (j : Fin T.numEdges) (x : Alg), x * btE K T j = x →
      ∀ (b : BTIdx T), ¬ keepR j b → B.repr x b = 0 := fun j x hx b₀ hnb => by
    have h2 : B.repr (x * btE K T j) b₀ = 0 := by
      conv_lhs => rw [← B.sum_repr x]
      rw [Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [smul_mul_assoc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hBb]
      by_cases hk : keepR j b
      · have hne : b ≠ b₀ := fun he => hnb (he ▸ hk)
        rw [(btBVec_mul_e K T b j).1 hk, ← hBb, B.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
      · rw [(btBVec_mul_e K T b j).2 hk, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rwa [hx] at h2
  -- Equivalence `(btProj i →ₗ[Alg] btProj j) ≃ₗ[K] {x : Alg // e_i * x = x ∧ x * e_j = x}`:
  let corner (i j : Fin T.numEdges) : Submodule K Alg :=
    { carrier := {x | btE K T i * x = x ∧ x * btE K T j = x}
      add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
      zero_mem' := ⟨mul_zero _, zero_mul _⟩
      smul_mem' := fun c _ hx =>
        ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
  let homCorner (i j : Fin T.numEdges) :
      (btProj K T i →ₗ[Alg] btProj K T j) ≃ₗ[K] corner i j :=
    let ei : btProj K T i := ⟨btE K T i, (hmemP i _).mpr (hidem i)⟩
    { toFun := fun f => ⟨(f ei).1,
        ⟨by have h1 := congrArg Subtype.val (f.map_smul (btE K T i) ei)
            have hei : btE K T i • ei = ei := Subtype.ext (hidem i)
            rw [hei] at h1; exact h1.symm,
         (hmemP j _).mp (f ei).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z =>
        { toFun := fun x => ⟨x.1 * z.1, (hmemP j _).mpr (by rw [mul_assoc, z.2.2])⟩
          map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
          map_smul' := fun a _ => Subtype.ext (mul_assoc a _ _) }
      left_inv := fun f => LinearMap.ext fun x => Subtype.ext (by
        have h1 := congrArg Subtype.val (f.map_smul x.1 ei)
        have hxe : x.1 • ei = x := Subtype.ext ((hmemP i x.1).mp x.2)
        rw [hxe] at h1; exact h1.symm)
      right_inv := fun z => Subtype.ext z.2.1 }
  -- 3. `End_B(P_j)` is `IsSplitLocalAlg K`:
  have hsp : ∀ j, IsSplitLocalAlg K (Module.End Alg (btProj K T j)) := fun j => by
    let E := Module.End Alg (btProj K T j)
    let ej : btProj K T j := ⟨btE K T j, (hmemP j _).mpr (hidem j)⟩
    let bLen : BTIdx T → ℕ
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl ⟨_, k⟩) => k.1 + 1
      | Sum.inr (Sum.inr i) => T.valency (btD0s T i).fst
    let radS : Submodule K Alg := Submodule.span K
      (Set.range fun s : {b : BTIdx T // 1 ≤ bLen b} => B s.1)
    have hmem_len : ∀ k d, 1 ≤ k → btCyc K T k d ∈ radS := fun k d hk => by
      rcases lt_trichotomy k (T.valency d.fst) with hlt | rfl | hgt'
      · have hs : btCyc K T k d = B (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩)) := by
          rw [hBb]; dsimp [btBVec]; rw [show k - 1 + 1 = k by omega]
        rw [hs]; exact Submodule.subset_span ⟨⟨_, by dsimp [bLen]; omega⟩, rfl⟩
      · rw [(btRel_basic K T).2.2.2.2.2.2.2.2.2.1]
        have hs : btSoc K T (btDIdx T d) = B (Sum.inr (Sum.inr (btDIdx T d))) :=
          (hBb (Sum.inr (Sum.inr (btDIdx T d)))).symm
        rw [hs]; exact Submodule.subset_span ⟨⟨Sum.inr (Sum.inr (btDIdx T d)),
          (hval.2.1 _).2.2⟩, rfl⟩
      · rw [hgt k d hgt']; exact radS.zero_mem
    let radPow : ℕ → Submodule K Alg := fun n =>
      Submodule.span K {x | ∃ (k : ℕ) (d : T.tree.Dart), n ≤ k ∧ x = btCyc K T k d}
    have hrp1 : radS ≤ radPow 1 := Submodule.span_le.mpr fun _ ⟨⟨b, hb⟩, he⟩ => by
      dsimp only at he; rw [← he, hBb]; rcases b with i | ⟨d, k⟩ | i
      · simp [bLen] at hb
      · exact Submodule.subset_span ⟨k.1 + 1, d, by omega, rfl⟩
      · exact Submodule.subset_span ⟨_, _, (hval.2.1 _).2.2, rfl⟩
    have hrp_mul : ∀ n x y, x ∈ radPow n → y ∈ radPow 1 → x * y ∈ radPow (n + 1) :=
      fun n x y hx hy => Submodule.span_induction
        (fun _ ⟨k₁, d₁, hk₁, he₁⟩ => Submodule.span_induction
          (fun _ ⟨k₂, d₂, hk₂, he₂⟩ => by
            subst he₁; subst he₂
            by_cases hd : d₂ = (T.nextDart)^[k₁] d₁
            · subst hd; rw [← hadd]; exact Submodule.subset_span ⟨k₁ + k₂, d₁, by omega, rfl⟩
            · rcases eq_or_ne k₁ 0 with rfl | hk1p
              · have hn0 : n = 0 := by omega
                subst hn0; obtain ⟨r₂, rfl⟩ : ∃ r, k₂ = r + 1 := ⟨k₂ - 1, by omega⟩
                rw [btCyc_zero, btCyc_succ, ← mul_assoc]
                by_cases hij : btDIdx T d₁ = btDIdx T d₂
                · rw [hij, (btRel_basic K T).2.2.2.1, ← btCyc_succ]
                  exact Submodule.subset_span ⟨r₂ + 1, d₂, by omega, rfl⟩
                · rw [(btRel_basic K T).2.2.2.2.2.1 _ _ hij, zero_mul]; exact (radPow 1).zero_mem
              · obtain ⟨r₁, rfl⟩ : ∃ r, k₁ = r + 1 := ⟨k₁ - 1, by omega⟩
                obtain ⟨r₂, rfl⟩ : ∃ r, k₂ = r + 1 := ⟨k₂ - 1, by omega⟩
                rw [hadd r₁ 1 d₁, btCyc_one K T _,
                  btCyc_succ K T r₂ d₂, mul_assoc,
                  ← mul_assoc (btA K T _), (btRel_basic K T).2.2.2.2.2.2.2.1 _ _
                    (by rwa [← Function.iterate_succ_apply' T.nextDart]), zero_mul, mul_zero]
                exact (radPow (n + 1)).zero_mem)
          (by simp) (fun _ _ _ _ u v => by rw [mul_add]; exact (radPow _).add_mem u v)
          (fun c _ _ u => by rw [mul_smul_comm]; exact (radPow _).smul_mem c u) hy)
        (by simp) (fun _ _ _ _ u v => by rw [add_mul]; exact (radPow _).add_mem u v)
        (fun c _ _ u => by rw [smul_mul_assoc]; exact (radPow _).smul_mem c u) hx
    have hM : ∃ M : ℕ, 1 ≤ M ∧ ∀ d : T.tree.Dart, T.valency d.fst < M :=
      ⟨(Finset.univ.sup fun d : T.tree.Dart => T.valency d.fst) + 1, by omega,
       fun d => Nat.lt_succ_of_le (Finset.le_sup (f := fun d : T.tree.Dart => T.valency d.fst)
         (Finset.mem_univ d))⟩
    rcases hM with ⟨M, hM1, hMlt⟩
    have hrp_bot : radPow M = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
      Submodule.span_induction (fun _ ⟨k, d, hk, he⟩ => by
        rw [he, hgt k d (lt_of_lt_of_le (hMlt d) hk)]) rfl
        (fun _ _ _ _ u v => by rw [u, v, add_zero]) (fun c _ _ u => by rw [u, smul_zero]) hx
    have hmul_c : ∀ f g : E, (homCorner j j (f * g)).1 =
        (homCorner j j g).1 * (homCorner j j f).1 := fun f g => by
      change (f (g ej)).1 = (g ej).1 * (f ej).1
      have := congrArg Subtype.val (f.map_smul (g ej).1 ej)
      rwa [show (g ej).1 • ej = g ej from Subtype.ext ((hmemP j _).mp (g ej).2)] at this
    have hrad_c : ∀ x : corner j j, B.repr x.1 (Sum.inl j) = 0 → x.1 ∈ radS := fun x hx0 => by
      have : x.1 = ∑ b : BTIdx T, B.repr x.1 b • B b := (B.sum_repr x.1).symm
      rw [this]; refine radS.sum_mem fun b _ => ?_
      rcases b with i | p | i
      · by_cases hij : i = j
        · subst hij; rw [hx0, zero_smul]; exact radS.zero_mem
        · rw [hreprR j x.1 x.2.2 (Sum.inl i) hij, zero_smul]; exact radS.zero_mem
      · exact radS.smul_mem _ (Submodule.subset_span ⟨⟨Sum.inr (Sum.inl p), by simp [bLen]⟩, rfl⟩)
      · exact radS.smul_mem _ (Submodule.subset_span
          ⟨⟨Sum.inr (Sum.inr i), (hval.2.1 _).2.2⟩, rfl⟩)
    let cMap : E →ₗ[K] K := (B.coord (Sum.inl j)).comp
      ((corner j j).subtype.comp (homCorner j j).toLinearMap)
    have hc1 : cMap 1 = 1 := by
      change B.repr (btE K T j) (Sum.inl j) = 1
      rw [show btE K T j = B (Sum.inl j) from (hBb (Sum.inl j)).symm]; simp
    have hnt : Nontrivial E :=
      ⟨⟨1, 0, fun h => one_ne_zero (α := K)
        (by have h0 := congrArg cMap h; rwa [hc1, map_zero] at h0)⟩⟩
    refine ⟨hnt, LinearMap.ker cMap, ?_, ?_, fun f =>
      ⟨cMap f, by change cMap (f - cMap f • (1 : E)) = 0; simp [hc1]⟩⟩
    · have h1 : ∀ z ∈ radPow 1, ∀ b' : BTIdx T, z * B b' ∈ radPow 1 ∧ B b' * z ∈ radPow 1 :=
        fun z hz b' => by
          have h21 : radPow 2 ≤ radPow 1 := Submodule.span_le.mpr fun _ ⟨k, d, hk, he⟩ =>
            Submodule.subset_span ⟨k, d, by omega, he⟩
          rw [hBb]; rcases b' with i | p | i
          · dsimp only [btBVec]
            exact ⟨Submodule.span_induction (fun _ ⟨k, d, hk, he⟩ => by
                subst he; obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
                rw [hadd r 1 d, btCyc_one K T _, mul_assoc]
                by_cases h : i = btDIdx T (T.nextDart ((T.nextDart)^[r] d))
                · rw [h, htgt, ← btCyc_one K T _, ← hadd]
                  exact Submodule.subset_span ⟨r + 1, d, hk, rfl⟩
                · rw [(btRel_basic K T).2.2.2.2.2.2.1 _ _ h, mul_zero]; exact (radPow 1).zero_mem)
              (by simp) (fun _ _ _ _ u v => by rw [add_mul]; exact (radPow 1).add_mem u v)
              (fun c _ _ u => by rw [smul_mul_assoc]; exact (radPow 1).smul_mem c u) hz,
             Submodule.span_induction (fun _ ⟨k, d, hk, he⟩ => by
                subst he; obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
                rw [btCyc_succ K T r d, ← mul_assoc]
                by_cases h : i = btDIdx T d
                · rw [h, (btRel_basic K T).2.2.2.1]
                  exact Submodule.subset_span ⟨r + 1, d, hk, (btCyc_succ K T r d).symm⟩
                · rw [(btRel_basic K T).2.2.2.2.2.1 _ _ h, zero_mul]; exact (radPow 1).zero_mem)
              (by simp) (fun _ _ _ _ u v => by rw [mul_add]; exact (radPow 1).add_mem u v)
              (fun c _ _ u => by rw [mul_smul_comm]; exact (radPow 1).smul_mem c u) hz⟩
          · have hp : btBVec K T (Sum.inr (Sum.inl p)) ∈ radPow 1 :=
              Submodule.subset_span ⟨p.2.1 + 1, p.1, by omega, rfl⟩
            exact ⟨h21 (hrp_mul 1 _ _ hz hp), h21 (hrp_mul 1 _ _ hp hz)⟩
          · have hp : btBVec K T (Sum.inr (Sum.inr i)) ∈ radPow 1 :=
              Submodule.subset_span ⟨_, _, (hval.2.1 _).2.2, rfl⟩
            exact ⟨h21 (hrp_mul 1 _ _ hz hp), h21 (hrp_mul 1 _ _ hp hz)⟩
      have h0c : ∀ z ∈ radPow 1, ∀ i, B.repr z (Sum.inl i) = 0 := fun z hz i =>
        Submodule.span_induction (fun _ ⟨k, d, hk, he⟩ => by
          subst he; rcases lt_trichotomy k (T.valency d.fst) with hlt | rfl | hgt'
          · rw [show btCyc K T k d = B (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩)) by
              rw [hBb]; dsimp [btBVec]; rw [show k - 1 + 1 = k by omega]]; simp
          · rw [(btRel_basic K T).2.2.2.2.2.2.2.2.2.1,
              show btSoc K T (btDIdx T d) = B (Sum.inr (Sum.inr (btDIdx T d))) from
                (hBb (Sum.inr (Sum.inr (btDIdx T d)))).symm]; simp
          · rw [hgt k d hgt']; simp)
        (by simp) (fun _ _ _ _ u v => by simp [u, v]) (fun c _ _ u => by simp [u]) hz
      intro f hf g
      have hz : (homCorner j j f).1 ∈ radPow 1 := hrp1 (hrad_c _ hf)
      have hpr : ∀ y : Alg, (homCorner j j f).1 * y ∈ radPow 1 ∧
          y * (homCorner j j f).1 ∈ radPow 1 := fun y => by
        have hy : y = ∑ b' : BTIdx T, B.repr y b' • B b' := (B.sum_repr y).symm
        refine ⟨?_, ?_⟩
        · rw [hy, Finset.mul_sum]; exact (radPow 1).sum_mem fun b' _ => by
            rw [mul_smul_comm]; exact (radPow 1).smul_mem _ (h1 _ hz b').1
        · rw [hy, Finset.sum_mul]; exact (radPow 1).sum_mem fun b' _ => by
            rw [smul_mul_assoc]; exact (radPow 1).smul_mem _ (h1 _ hz b').2
      exact ⟨by change B.repr (homCorner j j (f * g)).1 (Sum.inl j) = 0
                rw [hmul_c]; exact h0c _ (hpr _).2 j,
             by change B.repr (homCorner j j (g * f)).1 (Sum.inl j) = 0
                rw [hmul_c]; exact h0c _ (hpr _).1 j⟩
    · intro f hf
      have hf' : B.repr (homCorner j j f).1 (Sum.inl j) = 0 := hf
      have hpow : ∀ n, 1 ≤ n → (homCorner j j (f ^ n)).1 ∈ radPow n := by
        intro n; induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro _; rcases eq_or_ne n 0 with rfl | hn
          · simpa using hrp1 (hrad_c _ hf')
          · rw [pow_succ', hmul_c]; exact hrp_mul n _ _ (ih (by omega)) (hrp1 (hrad_c _ hf'))
      exact ⟨M, (homCorner j j).injective (Subtype.ext (by simpa [hrp_bot] using hpow M hM1))⟩
  -- 4. `P_i ≃ P_j → i = j` (since `B.coord (inl i)` vanishes on `x * e_j` for `i ≠ j`):
  have hni : ∀ i j, Nonempty (btProj K T i ≃ₗ[Alg] btProj K T j) → i = j := fun i j ⟨eqv⟩ => by
    by_contra hij
    let ei : btProj K T i := ⟨btE K T i, (hmemP i _).mpr (hidem i)⟩
    let ej : btProj K T j := ⟨btE K T j, (hmemP j _).mpr (hidem j)⟩
    let u := (eqv ei).1
    let v := (eqv.symm ej).1
    have huv : u * v = btE K T i := by
      have := congrArg (fun x => (eqv.symm x).1)
        (show eqv ei = u • ej from Subtype.ext ((hmemP j _).mp (eqv ei).2).symm)
      rw [eqv.symm_apply_apply, LinearEquiv.map_smul] at this; exact this.symm
    have h0 : ∀ b₁ b₂ : BTIdx T, B.repr (B b₁ * B b₂) (Sum.inl i) =
        if b₁ = Sum.inl i ∧ b₂ = Sum.inl i then 1 else 0 := fun b₁ b₂ => by
      have hpos : ∀ k d, 1 ≤ k → B.repr (btCyc K T k d) (Sum.inl i) = 0 := fun k d hk => by
        rcases lt_trichotomy k (T.valency d.fst) with hlt | rfl | hgt'
        · rw [show btCyc K T k d = B (Sum.inr (Sum.inl ⟨d, ⟨k - 1, by omega⟩⟩)) by
            rw [hBb]; dsimp [btBVec]; rw [show k - 1 + 1 = k by omega]]; simp
        · rw [(btRel_basic K T).2.2.2.2.2.2.2.2.2.1,
            show btSoc K T (btDIdx T d) = B (Sum.inr (Sum.inr (btDIdx T d))) from
              (hBb (Sum.inr (Sum.inr (btDIdx T d)))).symm]; simp
        · rw [hgt k d hgt']; simp
      have hcp : ∀ k₁ k₂ d₁ d₂, 1 ≤ k₁ + k₂ →
          B.repr (btCyc K T k₁ d₁ * btCyc K T k₂ d₂) (Sum.inl i) = 0 := fun k₁ k₂ d₁ d₂ hk => by
        rcases eq_or_ne k₁ 0 with rfl | h1
        · obtain ⟨r, rfl⟩ : ∃ r, k₂ = r + 1 := ⟨k₂ - 1, by omega⟩
          rw [btCyc_zero, btCyc_succ, ← mul_assoc]
          by_cases h : btDIdx T d₁ = btDIdx T d₂
          · rw [h, (btRel_basic K T).2.2.2.1, ← btCyc_succ]; exact hpos (r + 1) d₂ (by omega)
          · rw [(btRel_basic K T).2.2.2.2.2.1 _ _ h, zero_mul, map_zero]; rfl
        · rcases eq_or_ne k₂ 0 with rfl | h2
          · obtain ⟨r, rfl⟩ : ∃ r, k₁ = r + 1 := ⟨k₁ - 1, by omega⟩
            rw [btCyc_zero, hadd r 1 d₁, btCyc_one K T _, mul_assoc]
            by_cases h : btDIdx T d₂ = btDIdx T (T.nextDart ((T.nextDart)^[r] d₁))
            · rw [h, htgt, ← btCyc_one K T _, ← hadd]
              exact hpos (r + 1) d₁ (by omega)
            · rw [(btRel_basic K T).2.2.2.2.2.2.1 _ _ h, mul_zero, map_zero]; rfl
          · by_cases hd : d₂ = (T.nextDart)^[k₁] d₁
            · subst hd; rw [← hadd]; exact hpos _ _ hk
            · obtain ⟨r₁, rfl⟩ : ∃ r, k₁ = r + 1 := ⟨k₁ - 1, by omega⟩
              obtain ⟨r₂, rfl⟩ : ∃ r, k₂ = r + 1 := ⟨k₂ - 1, by omega⟩
              rw [hadd r₁ 1 d₁, btCyc_one K T _,
                btCyc_succ K T r₂ d₂, mul_assoc,
                ← mul_assoc (btA K T _), (btRel_basic K T).2.2.2.2.2.2.2.1 _ _
                  (by rwa [← Function.iterate_succ_apply' T.nextDart]),
                  zero_mul, mul_zero, map_zero]; rfl
      have hcv : ∀ b : BTIdx T, ∃ k d, btBVec K T b = btCyc K T k d ∧
          (k = 0 ↔ ∃ t, b = Sum.inl t) := fun b => by
        rcases b with t | ⟨d, k⟩ | t
        · exact ⟨0, btD0s T t, by
            dsimp only [btBVec]; rw [btCyc_zero, (btDIdx_spec T (btD0s T t)).2.1 t], by simp⟩
        · exact ⟨k.1 + 1, d, rfl, by simp⟩
        · exact ⟨_, _, rfl, by simp [Nat.ne_of_gt (hval.2.1 _).2.2]⟩
      rw [hBb, hBb]
      rcases b₁ with t₁ | p₁ | t₁ <;> rcases b₂ with t₂ | p₂ | t₂
      · dsimp [btBVec]; by_cases h12 : t₁ = t₂
        · subst h12; rw [hidem, show btE K T t₁ = B (Sum.inl t₁) from (hBb (Sum.inl t₁)).symm,
            B.repr_self, Finsupp.single_apply]
          by_cases hti : t₁ = i <;> simp [hti]
        · rw [horth _ _ h12, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          exact (if_neg fun h => h12 (Sum.inl.inj (h.1.trans h.2.symm))).symm
      all_goals (
        rcases hcv _ with ⟨k₁, d₁, e1, z1⟩; rcases hcv _ with ⟨k₂, d₂, e2, z2⟩
        rw [e1, e2, hcp k₁ k₂ d₁ d₂ (by
          by_contra h0'; have : k₁ = 0 ∧ k₂ = 0 := by omega
          rcases z1.mp this.1 with ⟨_, h'⟩; rcases z2.mp this.2 with ⟨_, h''⟩
          simp only [reduceCtorEq] at h' h'')]
        exact (if_neg (by rintro ⟨ha, hb⟩; simp only [reduceCtorEq] at ha hb)).symm)
    have h1 : B.repr (u * v) (Sum.inl i) = B.repr u (Sum.inl i) * B.repr v (Sum.inl i) := by
      conv_lhs => rw [← B.sum_repr u, ← B.sum_repr v]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, h0, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (Sum.inl i)]
      · rw [Finset.sum_eq_single (Sum.inl i)]
        · rw [if_pos ⟨rfl, rfl⟩, mul_comm]
        · intro b₁ _ hb
          exact if_neg fun (h : b₁ = Sum.inl i ∧ Sum.inl i = Sum.inl i) => hb h.1
        · intro hn
          exact absurd (Finset.mem_univ _) hn
      · intro b₂ _ hb
        exact Finset.sum_eq_zero fun b₁ _ =>
          if_neg fun (h : b₁ = Sum.inl i ∧ b₂ = Sum.inl i) => hb h.2
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    have hu0 : B.repr u (Sum.inl i) = 0 :=
      hreprR j u ((hmemP j _).mp (eqv ⟨btE K T i, (hmemP i _).mpr (hidem i)⟩).2)
        (Sum.inl i) hij
    rw [huv, show btE K T i = B (Sum.inl i) from (hBb (Sum.inl i)).symm, B.repr_self,
      Finsupp.single_eq_same, hu0, zero_mul] at h1
    exact one_ne_zero h1
  -- 5. Self-injectivity of `P_j` via `btTrace`: if `g soc_j ≠ 0`, `g` splits.
  have hinj_fac : ∀ (j : Fin T.numEdges) (Y : Type u) [AddCommGroup Y] [Module K Y]
      [Module Alg Y] [IsScalarTower K Alg Y] [FiniteDimensional K Y]
      (g : btProj K T j →ₗ[Alg] Y),
      (¬ ∃ r : Y →ₗ[Alg] btProj K T j, r.comp g = LinearMap.id) →
      g ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩ = 0 := by
    intro j Y _ _ _ _ _ g hnr; by_contra hgs
    rcases btTrace_spec K T with ⟨htr_sym, htr_nd⟩
    let tr := btTrace K T
    have hlam : ∃ lam : Y →ₗ[K] K,
        lam (g ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩) ≠ 0 := by
      by_contra hall
      exact hgs ((Module.forall_dual_apply_eq_zero_iff K _).mp fun lam =>
        Classical.not_not.mp fun hn => hall ⟨lam, hn⟩)
    rcases hlam with ⟨lam, hlam⟩
    let trMap : Alg →ₗ[K] Module.Dual K Alg :=
      { toFun := fun a => { toFun := fun b => tr (a * b)
                            map_add' := fun _ _ => by rw [mul_add, map_add]
                            map_smul' := fun c _ => by rw [mul_smul_comm, map_smul]; rfl }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
          change tr ((a₁ + a₂) * b) = tr (a₁ * b) + tr (a₂ * b); rw [add_mul, map_add]
        map_smul' := fun c a => LinearMap.ext fun b => by
          change tr ((c • a) * b) = c * tr (a * b); rw [smul_mul_assoc, map_smul]; rfl }
    have htr_inj : Function.Injective trMap := fun a₁ a₂ h => by
      by_contra hne; rcases htr_nd (a₁ - a₂) (sub_ne_zero.mpr hne) with ⟨b, hb⟩
      exact hb (by simpa [trMap, sub_mul, sub_eq_zero] using LinearMap.congr_fun h b)
    let trIso : Alg ≃ₗ[K] Module.Dual K Alg := LinearEquiv.ofBijective trMap
      ⟨htr_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp htr_inj⟩
    let dualAct : Y →ₗ[K] Module.Dual K Alg :=
      { toFun := fun y => { toFun := fun b => lam (b • y)
                            map_add' := fun _ _ => by rw [add_smul, map_add]
                            map_smul' := fun c _ => by rw [smul_assoc, map_smul]; rfl }
        map_add' := fun y₁ y₂ => LinearMap.ext fun b => by
          change lam (b • (y₁ + y₂)) = lam (b • y₁) + lam (b • y₂); rw [smul_add, map_add]
        map_smul' := fun c y => LinearMap.ext fun b => by
          change lam (b • (c • y)) = c * lam (b • y); rw [smul_comm, map_smul]; rfl }
    let ret : Y →ₗ[Alg] btProj K T j :=
      { toFun := fun y => ⟨trIso.symm (dualAct y) * btE K T j,
          (hmemP j _).mpr (by rw [mul_assoc, hidem])⟩
        map_add' := fun _ _ => Subtype.ext (by simp [add_mul])
        map_smul' := fun a y => Subtype.ext (by
          change trIso.symm (dualAct (a • y)) * btE K T j =
            a * (trIso.symm (dualAct y) * btE K T j)
          rw [← mul_assoc]; congr 1; apply trIso.injective; ext b
          rw [trIso.apply_symm_apply]
          change lam (b • a • y) = tr ((a * trIso.symm (dualAct y)) * b)
          rw [htr_sym, ← mul_assoc, htr_sym (b * a)]
          change _ = trIso (trIso.symm (dualAct y)) (b * a)
          rw [trIso.apply_symm_apply]; change lam (b • a • y) = lam ((b * a) • y)
          rw [mul_smul]) }
    let φ : Module.End Alg (btProj K T j) := ret.comp g
    let ej : btProj K T j := ⟨btE K T j, (hmemP j _).mpr (hidem j)⟩
    have hmul_soc : ∀ b : BTIdx T, b ≠ Sum.inl j → B b * btSoc K T j = 0 := fun b hne => by
      rw [hBb]; rcases b with i | ⟨d, k⟩ | i
      · exact (btE_mul_bVec K T i (Sum.inr (Sum.inr j))).2 fun h => hne (h ▸ rfl)
      · dsimp [btBVec]; rw [hadd k.1 1 d, btCyc_one K T _, mul_assoc,
          (hAsoc j _).1, mul_zero]
      · dsimp [btBVec, btSoc]; have := (hval.2.1 (btD0s T i).fst).2.2
        conv_lhs => rw [show T.valency (btD0s T i).fst =
          (T.valency (btD0s T i).fst - 1) + 1 by omega]
        rw [hadd, btCyc_one K T _, mul_assoc]
        change _ * (_ * btSoc K T j) = 0; rw [(hAsoc j _).1, mul_zero]
    have htr_nz : tr ((φ ej).1 * btSoc K T j) ≠ 0 := by
      change tr ((trIso.symm (dualAct (g ej)) * btE K T j) * btSoc K T j) ≠ 0
      have hEs : btE K T j * btSoc K T j = btSoc K T j :=
        (btE_mul_bVec K T j (Sum.inr (Sum.inr j))).1 rfl
      rw [mul_assoc, hEs]
      change trIso (trIso.symm (dualAct (g ej))) (btSoc K T j) ≠ 0
      rw [trIso.apply_symm_apply]; change lam (btSoc K T j • g ej) ≠ 0
      rw [← g.map_smul]
      have hse : btSoc K T j • ej = ⟨btSoc K T j,
          ⟨btSoc K T j, (btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl⟩⟩ :=
        Subtype.ext ((btBVec_mul_e K T (Sum.inr (Sum.inr j)) j).1 rfl)
      rwa [hse]
    have hφ_soc : ∀ ψ : Module.End Alg (btProj K T j),
        (ψ ej).1 * btSoc K T j = B.repr (ψ ej).1 (Sum.inl j) • btSoc K T j := fun ψ => by
      conv_lhs => rw [← B.sum_repr (ψ ej).1]
      rw [Finset.sum_mul, Finset.sum_eq_single (Sum.inl j)
        (fun b _ hb => by rw [smul_mul_assoc, hmul_soc b hb, smul_zero]) (by simp),
        smul_mul_assoc, hBb]
      have hEs : btE K T j * btSoc K T j = btSoc K T j :=
        (btE_mul_bVec K T j (Sum.inr (Sum.inr j))).1 rfl
      change _ • (btE K T j * btSoc K T j) = _; rw [hEs]
    have hunit : IsUnit φ := by
      by_contra hnu
      have hnil_φ : IsNilpotent φ := by
        rcases hsp j with ⟨hntE, N, hmulN, hnilN, hdecN⟩
        let _ : Nontrivial (Module.End Alg (btProj K T j)) := hntE
        rcases hdecN φ with ⟨c, hc⟩
        by_cases hc0 : c = 0
        · exact hnilN φ (by simpa [hc0] using hc)
        · exfalso; apply hnu
          let u := algebraMap K (Module.End Alg (btProj K T j)) c⁻¹ * (φ - algebraMap K _ c)
          have h1u : IsUnit (1 + u) := by
            rcases hnilN u (hmulN _ hc _).2 with ⟨k, hk⟩
            have hu' : IsUnit (1 - -u) :=
              isUnit_one_sub_of_nilp ⟨k, by rw [neg_pow, hk, mul_zero]⟩
            rwa [sub_neg_eq_add] at hu'
          have hφ_eq : φ = algebraMap K _ c * (1 + u) := by
            simp only [u, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0,
              map_one, one_mul, add_sub_cancel]
          rw [hφ_eq]
          exact (IsUnit.map (algebraMap K _) (Units.mk0 c hc0).isUnit).mul h1u
      rcases hnil_φ with ⟨m, hm⟩
      have hpow_s : ∀ n, ((φ ^ n) ej).1 * btSoc K T j =
          (B.repr (φ ej).1 (Sum.inl j)) ^ n • btSoc K T j := by
        intro n; induction n with
        | zero =>
          rw [pow_zero, pow_zero, one_smul]
          exact (btE_mul_bVec K T j (Sum.inr (Sum.inr j))).1 rfl
        | succ n ih =>
          have : ((φ ^ (n + 1)) ej).1 = ((φ ^ n) ej).1 * (φ ej).1 := by
            rw [pow_succ']; have := congrArg Subtype.val (φ.map_smul ((φ ^ n) ej).1 ej)
            rwa [show ((φ ^ n) ej).1 • ej = (φ ^ n) ej from
              Subtype.ext ((hmemP j _).mp ((φ ^ n) ej).2)] at this
          rw [this, mul_assoc, hφ_soc φ, mul_smul_comm, ih, smul_smul, pow_succ']
      have h0s := hpow_s m; rw [hm] at h0s
      change (0 : Alg) * _ = _ at h0s; rw [zero_mul] at h0s
      have hsnz : btSoc K T j ≠ 0 := fun hs =>
        one_ne_zero (by
          have : B.repr (B (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j)) = 0 := by
            rw [hBb]; change B.repr (btSoc K T j) _ = 0; simp [hs]
          rw [B.repr_self, Finsupp.single_eq_same] at this; exact this)
      have hc0 : B.repr (φ ej).1 (Sum.inl j) = 0 :=
        eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0s.symm).resolve_right hsnz)
      exact htr_nz (by rw [hφ_soc φ, hc0, zero_smul, map_zero])
    rcases hunit with ⟨u, hu⟩
    exact hnr ⟨u.inv.comp ret, by change u.inv * φ = 1; rw [← hu, u.inv_val]⟩
  exact ⟨hP_rk, hhom_rk, hsp, hni, hinj_fac⟩

/-! ### 7C. Canonical strings, subtree step count, and the `e × (m * e)` stable tube -/

/-- One-step dart transition in a Brauer tree string for letter `b : Bool`. -/
def btStep (T : BrauerTree) (d : T.tree.Dart) : Bool → T.tree.Dart
  | false => btPrev T d
  | true => (T.nextDart d.symm).symm

/-- Inverse one-step dart transition in a Brauer tree string for letter `b : Bool`. -/
def btStepInv (T : BrauerTree) (d : T.tree.Dart) : Bool → T.tree.Dart
  | false => T.nextDart d
  | true => (btPrev T d.symm).symm

lemma btStep_spec (T : BrauerTree) (d : T.tree.Dart) (b : Bool) :
    btStepInv T (btStep T d b) b = d ∧ btStep T (btStepInv T d b) b = d ∧
    btColor T (btStep T d b).fst = btColor T d.fst ∧
    btColor T (btStepInv T d b).fst = btColor T d.fst := by
  cases b
  · exact ⟨btNext_prev T d, btPrev_next T d, rfl, rfl⟩
  · refine ⟨by simp [btStep, btStepInv, btPrev_next],
      by simp [btStep, btStepInv, btNext_prev], ?_, ?_⟩
    · have h1 := btColor_adj T d.adj
      have h2 := btColor_adj T (T.nextDart d.symm).adj
      change btColor T d.symm.fst = _ at h1
      change btColor T (btStep T d true).fst = !btColor T d.symm.fst at h2
      rw [h2, h1, Bool.not_not]
    · have h1 := btColor_adj T d.adj
      have h2 := btColor_adj T (btPrev T d.symm).adj
      change btColor T d.symm.fst = _ at h1
      change btColor T (btStepInv T d true).fst = !btColor T d.symm.fst at h2
      rw [h2, h1, Bool.not_not]

/-- Dart reached at position `r` along a Brauer tree string `(d, bs)`. -/
def btDarts (T : BrauerTree) : T.tree.Dart → List Bool → ℕ → T.tree.Dart
  | d, _, 0 => d
  | d, [], _ + 1 => d
  | d, b :: bs, k + 1 => btDarts T (btStep T d b) bs k

lemma btDarts_basic (T : BrauerTree) :
    (∀ d bs k, btColor T (btDarts T d bs k).fst = btColor T d.fst) ∧
    (∀ d bs k (hk : k < bs.length),
      btDarts T d bs (k + 1) = btStep T (btDarts T d bs k) (bs[k]'hk)) ∧
    (∀ d bs₁ bs₂ k, k ≤ bs₁.length → btDarts T d (bs₁ ++ bs₂) k = btDarts T d bs₁ k) ∧
    (∀ d bs₁ bs₂ k, btDarts T d (bs₁ ++ bs₂) (bs₁.length + k) =
      btDarts T (btDarts T d bs₁ bs₁.length) bs₂ k) ∧
    (∀ d r b, btDarts T d (List.replicate r b) r = (fun x => btStep T x b)^[r] d) := by
  have hc : ∀ d bs k, btColor T (btDarts T d bs k).fst = btColor T d.fst := by
    intro d bs; revert d; induction bs with
    | nil => intro d k; cases k <;> rfl
    | cons b bs ih =>
      intro d k; cases k
      · rfl
      · exact (ih _ _).trans (btStep_spec T d b).2.2.1
  have hs : ∀ d bs k (hk : k < bs.length),
      btDarts T d bs (k + 1) = btStep T (btDarts T d bs k) (bs[k]'hk) := by
    intro d bs; revert d; induction bs with
    | nil => intro _ _ h; cases h
    | cons b bs ih =>
      intro d k hk; cases k
      · simp [btDarts]
      · exact ih (btStep T d b) _ (Nat.lt_of_succ_lt_succ hk)
  have ha1 : ∀ d bs₁ bs₂ k, k ≤ bs₁.length → btDarts T d (bs₁ ++ bs₂) k = btDarts T d bs₁ k := by
    intro d bs₁; revert d; induction bs₁ with
    | nil => intro d bs₂ k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [btDarts]
    | cons b bs₁ ih =>
      intro d bs₂ k hk; cases k
      · rfl
      · exact ih (btStep T d b) bs₂ _ (Nat.le_of_succ_le_succ hk)
  have ha2 : ∀ d bs₁ bs₂ k, btDarts T d (bs₁ ++ bs₂) (bs₁.length + k) =
      btDarts T (btDarts T d bs₁ bs₁.length) bs₂ k := by
    intro d bs₁; revert d; induction bs₁ with
    | nil => intro d bs₂ k; simp [btDarts]
    | cons b bs₁ ih =>
      intro d bs₂ k; simpa [List.cons_append, Nat.succ_add, btDarts] using ih (btStep T d b) bs₂ k
  have hr : ∀ d r b, btDarts T d (List.replicate r b) r = (fun x => btStep T x b)^[r] d := by
    intro d r b; revert d; induction r with
    | zero => intro _; rfl
    | succ r ih => intro d; exact ih (btStep T d b)
  exact ⟨hc, hs, ha1, ha2, hr⟩

/-- Shared vertex of a maximal monochromatic run of letter `b` at dart `d`. -/
def btRunVert (T : BrauerTree) (d : T.tree.Dart) (b : Bool) : T.V :=
  if b then d.snd else d.fst

private lemma btRunVert_step (T : BrauerTree) (d : T.tree.Dart) (b : Bool) :
    btRunVert T (btStep T d b) b = btRunVert T d b := by
  cases b <;> rfl

/-- Validity predicate for canonical Brauer tree strings `(d, bs)`. -/
def btValid (T : BrauerTree) (s : T.tree.Dart × List Bool) : Prop :=
  btColor T s.1.fst = false ∧
  ∀ (p r : ℕ) (b : Bool), 0 < r → (hp : p + r ≤ s.2.length) →
    (∀ t (ht : t < r), s.2[p + t]'(by omega) = b) →
    r < T.valency (btRunVert T (btDarts T s.1 s.2 p) b)

/-- Raw Brauer tree string data `(startDart, letters)`. -/
abbrev BTStr (T : BrauerTree) := T.tree.Dart × List Bool

/-- Underlying `K`-vector space `Fin (s.2.length + 1) -> K` of a string `s`. -/
abbrev btStrSpace (K : Type u) {T : BrauerTree} (s : BTStr T) : Type u :=
  Fin (s.2.length + 1) → K

lemma btStrActHom_exists (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) :
    let _ := T.instDecidableEq
    ∃ φ : BrauerTreeAlgebra K T →ₐ[K] Module.End K (btStrSpace K s),
      (∀ (ε : T.Edge) (v : btStrSpace K s) (p : Fin (s.2.length + 1)),
        φ (btMk K T (FreeAlgebra.ι K (Sum.inl ε))) v p =
          if (btDarts T s.1 s.2 p.1).edge = ε.1 then v p else 0) ∧
      (∀ (d : T.tree.Dart) (v : btStrSpace K s) (q : Fin (s.2.length + 1)),
        btColor T d.fst = false →
        φ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v q =
          if hq : 0 < q.1 then
            if s.2[q.1 - 1]'(Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hq))
                (Nat.le_of_lt_succ q.2)) = false ∧ d = btDarts T s.1 s.2 q.1 then
              v ⟨q.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩ else 0
          else 0) ∧
      (∀ (d : T.tree.Dart) (v : btStrSpace K s) (q : Fin (s.2.length + 1)),
        btColor T d.fst = true →
        φ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v q =
          if hq : q.1 < s.2.length then
            if s.2[q.1]'hq = true ∧ d = (btDarts T s.1 s.2 q.1).symm then
              v ⟨q.1 + 1, Nat.succ_lt_succ hq⟩ else 0
          else 0) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  let V := btStrSpace K s; let n := s.2.length; let ds := btDarts T s.1 s.2
  let eOp : T.Edge → Module.End K V := fun ε =>
    LinearMap.pi fun p => if (ds p.1).edge = ε.1 then LinearMap.proj p else 0
  let aImg : T.tree.Dart → Fin (n + 1) → V := fun d p =>
    if btColor T d.fst = false then
      if hp : p.1 < n then
        if s.2[p.1]'hp = false ∧ d = ds (p.1 + 1) then Pi.single ⟨p.1 + 1, by omega⟩ 1 else 0
      else 0
    else
      if hp : 0 < p.1 then
        if s.2[p.1 - 1]'(by omega) = true ∧ d = (ds (p.1 - 1)).symm then
          Pi.single ⟨p.1 - 1, by omega⟩ 1 else 0
      else 0
  let aOp : T.tree.Dart → Module.End K V := fun d =>
    ∑ p : Fin (n + 1), (LinearMap.proj p).smulRight (aImg d p)
  have ha_s : ∀ d (p : Fin (n + 1)), aOp d (Pi.single p 1) = aImg d p := fun d p => by
    dsimp only [aOp]; rw [LinearMap.sum_apply, Finset.sum_eq_single p
      (fun q _ hq => by
        rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hq, zero_smul])
      (fun hn => absurd (Finset.mem_univ p) hn)]
    rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same, one_smul]
  have he_s : ∀ ε (p : Fin (n + 1)), eOp ε (Pi.single p 1) =
      if (ds p.1).edge = ε.1 then Pi.single p 1 else 0 := fun ε p => by
    ext q
    have hL : eOp ε (Pi.single p (1 : K)) q =
        if (ds q.1).edge = ε.1 then (Pi.single p (1 : K) : V) q else 0 := by
      dsimp only [eOp]; rw [LinearMap.pi_apply]; split_ifs <;> rfl
    rw [hL]; by_cases hqp : q = p
    · subst hqp; split_ifs <;> rfl
    · split_ifs <;> simp [Pi.single_eq_of_ne hqp]
  have hext : ∀ {f g : Module.End K V}, (∀ p, f (Pi.single p 1) = g (Pi.single p 1)) → f = g :=
    fun h => LinearMap.ext fun v => by
      rw [show v = ∑ p : Fin (n + 1), v p • Pi.single p (1 : K) from
        funext fun p => by simp [Pi.single_apply], map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, map_smul, h p]
  let phi : FreeAlgebra K (T.Edge ⊕ T.tree.Dart) →ₐ[K] Module.End K V :=
    FreeAlgebra.lift K (Sum.elim eOp aOp)
  suffices hrel : ∀ ⦃x y⦄, BrauerTreeRel K T x y → phi x = phi y by
    refine ⟨RingQuot.liftAlgHom K ⟨phi, hrel⟩, fun ε v p => ?_, fun d v q hc => ?_,
      fun d v q hc => ?_⟩
    · simp only [btMk, RingQuot.liftAlgHom_mkAlgHom_apply, phi, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, eOp, LinearMap.pi_apply]; split_ifs <;> rfl
    · have hsum : (RingQuot.liftAlgHom K ⟨phi, hrel⟩ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v) q =
          ∑ p : Fin (n + 1), v p * aImg d p q := by
        have h1 : RingQuot.liftAlgHom K ⟨phi, hrel⟩ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v =
            ∑ p : Fin (n + 1), v p • aImg d p := by
          simp only [btMk, RingQuot.liftAlgHom_mkAlgHom_apply, phi, FreeAlgebra.lift_ι_apply,
            Sum.elim_inr, aOp, LinearMap.sum_apply, LinearMap.smulRight_apply]; rfl
        rw [h1, Finset.sum_apply]; rfl
      rw [hsum]
      by_cases hq : 0 < q.1
      · rw [dif_pos hq, Finset.sum_eq_single ⟨q.1 - 1, by omega⟩
          (fun p _ hp => by
            dsimp only [aImg]; rw [if_pos hc]
            split_ifs with u1 u2
            · rw [Pi.single_eq_of_ne fun he => hp (Fin.ext (by
                have := congrArg Fin.val he; dsimp only at this ⊢; omega)), mul_zero]
            · exact mul_zero _
            · exact mul_zero _)
          (fun hn => absurd (Finset.mem_univ _) hn)]
        dsimp only [aImg]
        rw [if_pos hc, dif_pos (show q.1 - 1 < n by have := q.2; omega)]
        have hqq : (⟨q.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = q := Fin.ext (by dsimp only; omega)
        by_cases hcond : s.2[q.1 - 1]'(by have := q.2; omega) = false ∧ d = ds q.1
        · have hcond' : s.2[q.1 - 1]'(by have := q.2; omega) = false ∧ d = ds (q.1 - 1 + 1) := by
            rwa [show q.1 - 1 + 1 = q.1 by omega]
          rw [if_pos hcond', if_pos hcond, hqq, Pi.single_eq_same, mul_one]
        · have hcond' : ¬ (s.2[q.1 - 1]'(by have := q.2; omega) = false ∧
              d = ds (q.1 - 1 + 1)) := by rwa [show q.1 - 1 + 1 = q.1 by omega]
          rw [if_neg hcond', if_neg hcond, Pi.zero_apply, mul_zero]
      · rw [dif_neg hq]; refine Finset.sum_eq_zero fun p _ => ?_
        dsimp only [aImg]; rw [if_pos hc]
        split_ifs with u1 u2
        · rw [Pi.single_eq_of_ne (fun he => by
            have := congrArg Fin.val he; dsimp only at this; omega), mul_zero]
        · exact mul_zero _
        · exact mul_zero _
    · have hsum : (RingQuot.liftAlgHom K ⟨phi, hrel⟩ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v) q =
          ∑ p : Fin (n + 1), v p * aImg d p q := by
        have h1 : RingQuot.liftAlgHom K ⟨phi, hrel⟩ (btMk K T (FreeAlgebra.ι K (Sum.inr d))) v =
            ∑ p : Fin (n + 1), v p • aImg d p := by
          simp only [btMk, RingQuot.liftAlgHom_mkAlgHom_apply, phi, FreeAlgebra.lift_ι_apply,
            Sum.elim_inr, aOp, LinearMap.sum_apply, LinearMap.smulRight_apply]; rfl
        rw [h1, Finset.sum_apply]; rfl
      rw [hsum]
      have hnc : ¬ btColor T d.fst = false := by rw [hc]; exact Bool.noConfusion
      by_cases hq : q.1 < s.2.length
      · rw [dif_pos hq, Finset.sum_eq_single (⟨q.1 + 1, Nat.succ_lt_succ hq⟩ : Fin (n + 1))
          (fun p _ hp => by
            dsimp only [aImg]; rw [if_neg hnc]
            split_ifs with u1 u2
            · rw [Pi.single_eq_of_ne fun he => hp (Fin.ext (by
                have := congrArg Fin.val he; dsimp only at this ⊢; omega)), mul_zero]
            · exact mul_zero _
            · exact mul_zero _)
          (fun hn => absurd (Finset.mem_univ _) hn)]
        dsimp only [aImg]; rw [if_neg hnc, dif_pos (Nat.succ_pos q.1)]
        have hqq : (⟨q.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = q := Fin.ext (Nat.add_sub_cancel _ _)
        by_cases hcond : s.2[q.1]'hq = true ∧ d = (ds q.1).symm
        · have hcond' : s.2[q.1 + 1 - 1]'(by omega) = true ∧ d = (ds (q.1 + 1 - 1)).symm := by
            simpa only [Nat.add_sub_cancel] using hcond
          rw [if_pos hcond', if_pos hcond, hqq, Pi.single_eq_same, mul_one]
        · have hcond' : ¬ (s.2[q.1 + 1 - 1]'(by omega) = true ∧ d = (ds (q.1 + 1 - 1)).symm) := by
            simpa only [Nat.add_sub_cancel] using hcond
          rw [if_neg hcond', if_neg hcond, Pi.zero_apply, mul_zero]
      · rw [dif_neg hq]; refine Finset.sum_eq_zero fun p _ => ?_
        dsimp only [aImg]; rw [if_neg hnc]
        split_ifs with u1 u2
        · rw [Pi.single_eq_of_ne (fun he => by
            have h0 := congrArg Fin.val he; dsimp only at h0
            have : p.1 < s.2.length + 1 := p.2; omega), mul_zero]
        · exact mul_zero _
        · exact mul_zero _
  intro x y hr
  rcases btDarts_basic T with ⟨hd_col, hd_step, _, _, _⟩
  have hphi_0 : ∀ d' v, phi (brauerCyclePath K T 0 d') v =
      eOp ⟨d'.edge, d'.edge_mem⟩ v := fun d' v => by
    simp only [phi, brauerCyclePath, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  have hphi_s : ∀ k d' v, phi (brauerCyclePath K T (k + 1) d') v =
      aOp d' (phi (brauerCyclePath K T k (T.nextDart d')) v) := fun k d' v => by
    simp only [phi, brauerCyclePath, map_mul, Module.End.mul_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  have hcyc0 : ∀ (d : T.tree.Dart) (p : Fin (n + 1)),
      phi (brauerCyclePath K T (T.valency d.fst) d) (Pi.single p 1) = 0 := fun d p => by
    have hv := ((btValency_spec T).2.1 d.fst).2.2
    by_cases hc : btColor T d.fst = false
    · have hrun : ∀ (k : ℕ) (d' : T.tree.Dart) (q : Fin (n + 1)),
          btColor T d'.fst = false →
          phi (brauerCyclePath K T k d') (Pi.single q 1) ≠ 0 →
          ∃ hqk : q.1 + k ≤ n, ∀ t (ht : t < k), s.2[q.1 + t]'(by omega) = false := by
        intro k; induction k with
        | zero => intro _ q _ _; exact ⟨by omega, fun _ h => by omega⟩
        | succ k ih =>
          intro d' q hc' hnz
          have hnz' : phi (brauerCyclePath K T k (T.nextDart d')) (Pi.single q 1) ≠ 0 :=
            fun h0 => hnz (by rw [hphi_s, h0, map_zero])
          rcases ih (T.nextDart d') q hc' hnz' with ⟨hqk, hfl⟩
          have hval_k : ∀ r (d'' : T.tree.Dart) (q' : Fin (n + 1)),
              btColor T d''.fst = false →
              phi (brauerCyclePath K T r d'') (Pi.single q' 1) = 0 ∨
              (∃ hle : q'.1 + r ≤ n, phi (brauerCyclePath K T r d'') (Pi.single q' 1) =
                Pi.single ⟨q'.1 + r, by omega⟩ 1) := by
            intro r; induction r with
            | zero =>
              intro d'' q' _; rw [hphi_0, he_s]
              split_ifs; exacts [Or.inr ⟨by omega, rfl⟩, Or.inl rfl]
            | succ r ihr =>
              intro d'' q' hc''
              rcases ihr (T.nextDart d'') q' hc'' with h0 | ⟨hle, heq⟩
              · exact Or.inl (by rw [hphi_s, h0, map_zero])
              · rw [hphi_s, heq, ha_s]; dsimp only [aImg]
                rw [if_pos hc'']; split_ifs with h1 h2
                · exact Or.inr ⟨by omega, rfl⟩
                · exact Or.inl rfl
                · exact Or.inl rfl
          rcases hval_k k (T.nextDart d') q hc' with h0 | ⟨hle, heq⟩
          · exact absurd h0 hnz'
          · rw [hphi_s, heq, ha_s] at hnz; dsimp only [aImg] at hnz
            rw [if_pos hc'] at hnz
            by_cases hlt : q.1 + k < n
            · rw [dif_pos hlt] at hnz; by_cases hm : s.2[q.1 + k] = false ∧ d' = ds (q.1 + k + 1)
              · exact ⟨by omega, fun t ht => by
                  rcases eq_or_ne t k with rfl | hne
                  · exact hm.1
                  · exact hfl t (by omega)⟩
              · rw [if_neg hm] at hnz; exact absurd rfl hnz
            · rw [dif_neg hlt] at hnz; exact absurd rfl hnz
      by_contra hnz
      rcases hrun (T.valency d.fst) d p hc hnz with ⟨hle, hfl⟩
      have hdf : d.fst = (ds p.1).fst := by
        have h1 : aOp d (phi (brauerCyclePath K T (T.valency d.fst - 1) (T.nextDart d))
            (Pi.single p 1)) ≠ 0 := by
          rwa [show T.valency d.fst = (T.valency d.fst - 1) + 1 by omega, hphi_s] at hnz
        have hst : ∀ k q (hq : q + k ≤ n), (∀ t (ht : t < k), s.2[q + t]'(by omega) = false) →
            (ds (q + k)).fst = (ds q).fst := by
          intro k; induction k with
          | zero => intro _ _ _; rfl
          | succ k ih =>
            intro q hq hf
            dsimp only [ds]
            rw [show q + (k + 1) = q + k + 1 by omega, hd_step s.1 s.2 (q + k) (by omega),
              hf k (by omega)]; exact ih q (by omega) fun t ht => hf t (by omega)
        have hsupp : ∀ r (d' : T.tree.Dart), btColor T d'.fst = false →
            ∀ v : V, phi (brauerCyclePath K T r d') (Pi.single p 1) = v →
            v ≠ 0 → ∃ hle' : p.1 + r ≤ n, v = Pi.single ⟨p.1 + r, by omega⟩ 1 := by
          intro r; induction r with
          | zero =>
            intro d' _ _ hv hn; subst hv; rw [hphi_0, he_s] at hn ⊢
            by_cases he : (ds p.1).edge = d'.edge
            · rw [if_pos he]; exact ⟨by omega, rfl⟩
            · rw [if_neg he] at hn; exact absurd rfl hn
          | succ r ihr =>
            intro d' hc' _ hv hn; subst hv
            rcases ihr (T.nextDart d') hc' _ rfl (fun h0 => hn (by
              rw [hphi_s, h0, map_zero])) with ⟨hl', he'⟩
            rw [hphi_s, he', ha_s] at hn ⊢; dsimp only [aImg] at hn ⊢; rw [if_pos hc'] at hn ⊢
            by_cases u1 : p.1 + r < n
            · rw [dif_pos u1] at hn ⊢
              by_cases u2 : s.2[p.1 + r] = false ∧ d' = ds (p.1 + r + 1)
              · rw [if_pos u2]; exact ⟨by omega, rfl⟩
              · rw [if_neg u2] at hn; exact absurd rfl hn
            · rw [dif_neg u1] at hn; exact absurd rfl hn
        rcases hsupp (T.valency d.fst - 1) (T.nextDart d) hc _ rfl
          (fun h0 => h1 (by rw [h0, map_zero])) with ⟨hl', he'⟩
        rw [he', ha_s] at h1; dsimp only [aImg] at h1; rw [if_pos hc] at h1
        have u1 : p.1 + (T.valency d.fst - 1) < n := by omega
        rw [dif_pos u1] at h1
        have u2 : s.2[p.1 + (T.valency d.fst - 1)] = false ∧
            d = ds (p.1 + (T.valency d.fst - 1) + 1) :=
          Classical.byContradiction fun hn => h1 (if_neg hn)
        rw [u2.2, show p.1 + (T.valency d.fst - 1) + 1 = p.1 + T.valency d.fst by omega]
        exact hst _ _ hle hfl
      exact Nat.lt_irrefl _ (hdf ▸ hs.2 p.1 (T.valency d.fst) false hv hle hfl)
    · have hrun : ∀ r (d' : T.tree.Dart), ¬ btColor T d'.fst = false →
          phi (brauerCyclePath K T r d') (Pi.single p 1) ≠ 0 →
          ∃ hrp : r ≤ p.1, (∀ t (ht : t < r), s.2[p.1 - r + t]'(by have := p.2; omega) = true) ∧
          phi (brauerCyclePath K T r d') (Pi.single p 1) =
            Pi.single ⟨p.1 - r, by have := p.2; omega⟩ 1 ∧
          (r = 0 ∨ d'.fst = (ds (p.1 - r)).snd) := by
        intro r; induction r with
        | zero =>
          intro d' _ hn; rw [hphi_0, he_s] at hn
          have he : (ds p.1).edge = d'.edge := Classical.byContradiction fun h => hn (if_neg h)
          exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
            by rw [hphi_0, he_s, if_pos he]; rfl, Or.inl rfl⟩
        | succ r ihr =>
          intro d' hc' hn
          rcases ihr (T.nextDart d') hc' (fun h0 => hn (by
            rw [hphi_s, h0, map_zero])) with ⟨hrp, htr, heq, _⟩
          rw [hphi_s, heq, ha_s] at hn; dsimp only [aImg] at hn
          rw [if_neg hc'] at hn
          have u1 : 0 < p.1 - r := Classical.byContradiction fun h => hn (dif_neg h)
          rw [dif_pos u1] at hn
          have u2 : s.2[p.1 - r - 1] = true ∧ d' = (ds (p.1 - r - 1)).symm :=
            Classical.byContradiction fun h => hn (if_neg h)
          refine ⟨by omega, fun t ht => ?_, ?_, Or.inr (by
            rw [u2.2, show p.1 - r - 1 = p.1 - (r + 1) by omega]; rfl)⟩
          · rcases eq_or_ne t 0 with rfl | ht0
            · simpa [show p.1 - (r + 1) = p.1 - r - 1 by omega] using u2.1
            · simpa [show p.1 - (r + 1) + t = p.1 - r + (t - 1) by omega] using
                htr (t - 1) (by omega)
          · rw [hphi_s, heq, ha_s]; dsimp only [aImg]
            rw [if_neg hc', dif_pos u1, if_pos u2]; congr 1
      by_contra hnz
      rcases hrun (T.valency d.fst) d hc hnz with ⟨hrp, htr, _, hfd⟩
      have hdf : d.fst = (ds (p.1 - T.valency d.fst)).snd := hfd.resolve_left (by omega)
      have hlt := hs.2 (p.1 - T.valency d.fst) (T.valency d.fst) true hv (by omega) htr
      change T.valency d.fst < T.valency (ds (p.1 - T.valency d.fst)).snd at hlt
      rw [← hdf] at hlt; exact Nat.lt_irrefl _ hlt
  cases hr with
  | idem ε =>
    exact hext fun p => by
      simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inl]
      rw [he_s]; split_ifs with h <;> simp [he_s, h]
  | orth ε₁ ε₂ hne =>
    exact hext fun p => by
      simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inl,
        map_zero, LinearMap.zero_apply]
      rw [he_s]; split_ifs with h
      · rw [he_s, if_neg fun h' => hne (Subtype.ext (h'.symm.trans h))]
      · exact map_zero _
  | sum_one =>
    exact hext fun p => by
      simp only [phi, map_sum, map_one, LinearMap.sum_apply, Module.End.one_apply,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl]; dsimp only [BrauerTree.allEdges]
      simp_rw [he_s]
      rw [Finset.sum_eq_single (⟨(ds p.1).edge, (ds p.1).edge_mem⟩ : T.Edge)
        (fun ε _ h => if_neg fun he => h (Subtype.ext he.symm))
        (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]
  | arrow_src d =>
    exact hext fun p => by
      simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
        Sum.elim_inl, Sum.elim_inr]
      rw [ha_s]; dsimp only [aImg]; split_ifs with c1 u1 u2 u1 u2
      · rw [he_s, if_pos (congrArg SimpleGraph.Dart.edge u2.2.symm)]
      · exact map_zero _
      · exact map_zero _
      · rw [he_s, if_pos (by dsimp only; rw [u2.2, SimpleGraph.Dart.edge_symm])]
      · exact map_zero _
      · exact map_zero _
  | arrow_tgt d =>
    exact hext fun p => by
      simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
        Sum.elim_inl, Sum.elim_inr]; rw [he_s, ha_s]; dsimp only [aImg]
      by_cases he : (ds p.1).edge = (T.nextDart d).edge
      · rw [if_pos he, ha_s]
      · rw [if_neg he, map_zero]; symm; split_ifs with c1 u1 u2 u1 u2
        · exfalso; apply he; dsimp only [ds] at u2 ⊢
          rw [u2.2, hd_step s.1 s.2 p.1 u1, u2.1]; change _ =
          (T.nextDart (btPrev T _)).edge
          rw [btNext_prev]
        · rfl
        · rfl
        · exfalso; apply he; rw [u2.2]
          have : ds p.1 = (T.nextDart (ds (p.1 - 1)).symm).symm := by
            conv_lhs => rw [show p.1 = p.1 - 1 + 1 by omega]
            dsimp only [ds]; rw [hd_step s.1 s.2 (p.1 - 1) (by omega), u2.1]; rfl
          rw [this, SimpleGraph.Dart.edge_symm]
        · rfl
        · rfl
  | cross_zero d₁ d₂ hne =>
    exact hext fun p => by
      simp only [phi, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, Sum.elim_inr,
        map_zero, LinearMap.zero_apply]; rw [ha_s]; dsimp only [aImg]
      split_ifs with c2 u1 u2 u1 u2
      · rw [ha_s]; dsimp only [aImg]; split_ifs with c1 v1 v2 v1 v2
        · exfalso; apply hne
          dsimp only [ds] at u2 v2; rw [v2.2, hd_step s.1 s.2 (p.1 + 1) v1, v2.1, ← u2.2]; rfl
        · rfl
        · rfl
        · exfalso; simp [u2.1] at v2
        · rfl
        · rfl
      · exact map_zero _
      · exact map_zero _
      · rw [ha_s]; dsimp only [aImg]; split_ifs with c1 v1 v2 v1 v2
        · exfalso; have : p.1 - 1 < n := v1
          have := u2.1.symm.trans v2.1; cases this
        · rfl
        · rfl
        · exfalso; apply hne
          have : ds (p.1 - 1) = (T.nextDart (ds (p.1 - 1 - 1)).symm).symm := by
            conv_lhs => rw [show p.1 - 1 = p.1 - 1 - 1 + 1 by omega]
            dsimp only [ds]; rw [hd_step s.1 s.2 (p.1 - 1 - 1) (by omega), v2.1]; rfl
          rw [u2.2, v2.2, this, SimpleGraph.Dart.symm_symm]; rfl
        · rfl
        · rfl
      · exact map_zero _
      · exact map_zero _
  | cycle_eq d =>
    exact hext fun p => by rw [hcyc0, hcyc0]

/-- Left `BrauerTreeAlgebra K T`-action homomorphism on a valid string module. -/
noncomputable def btStrActHom (K : Type u) [Field K] (T : BrauerTree) (s : BTStr T)
    (hs : btValid T s) : BrauerTreeAlgebra K T →ₐ[K] Module.End K (btStrSpace K s) :=
  (btStrActHom_exists K T s hs).choose

/-- Tree half-space `btSide T d`: vertices on the `d.snd`-side of the edge `d` (characterized by
the unique simple path in `T.tree` from `d.fst` to `w` passing through `d.snd`). -/
private noncomputable def btSide (T : BrauerTree) (d : T.tree.Dart) : Finset T.V := by
  let _ := T.instFintype; let _ := T.instDecidableEq
  exact Finset.univ.filter fun w =>
    d.snd ∈ (Classical.choose (treePathU T.isTree d.fst w)).1.support

private noncomputable def btSub (T : BrauerTree) (d : T.tree.Dart) : ℕ :=
  let _ := T.instDecidableEq
  (if T.vStar ∈ btSide T d then (T.mult - 1) * T.numEdges else 0) + (btSide T d).card

private lemma btSub_spec (T : BrauerTree) (d : T.tree.Dart) :
    1 ≤ btSub T d ∧
    btSub T d + btSub T d.symm = T.mult * T.numEdges + 1 ∧
    btSub T d = 1 + ∑ k : Fin (T.valency d.snd - 1),
      btSub T ((T.nextDart)^[k.1 + 1] d.symm) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hmem : ∀ (x : T.tree.Dart) (w : T.V), w ∈ btSide T x ↔
      ∃ p : T.tree.Walk x.snd w, p.IsPath ∧ x.fst ∉ p.support := fun x w => by
    simp only [btSide, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize (Classical.choose _ : T.tree.Path x.fst w) = q
    have hq : ∀ r : T.tree.Path x.fst w, r = q := fun r => treePathEq T.isTree r q
    refine ⟨fun hm => ?_, fun ⟨p, hp, hnf⟩ => ?_⟩
    · cases hqw : q.1 with
      | nil =>
        have hq0 : x.snd ∈ q.1.support := hm
        rw [hqw] at hq0; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq0
        exact absurd hq0.symm (T.tree.ne_of_adj x.adj)
      | @cons _ u _ ha p =>
        have hqp := q.2; rw [hqw, SimpleGraph.Walk.cons_isPath_iff] at hqp
        by_cases hu : u = x.snd
        · subst hu; exact ⟨p, hqp.1, hqp.2⟩
        · have hms : x.snd ∈ p.support := by
            have hm' : x.snd ∈ q.1.support := hm
            rw [hqw, SimpleGraph.Walk.support_cons, List.mem_cons] at hm'
            exact hm'.resolve_left (T.tree.ne_of_adj x.adj).symm
          let p1 := p.takeUntil x.snd hms
          have hp1 : p1.IsPath := hqp.1.takeUntil hms
          have h1 : (⟨SimpleGraph.Walk.cons ha p1, (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
              ⟨hp1, fun h => hqp.2 (p.support_takeUntil_subset_support hms h)⟩⟩ :
              T.tree.Path x.fst x.snd) =
            ⟨SimpleGraph.Walk.cons x.adj .nil, by simp [T.tree.ne_of_adj x.adj]⟩ :=
            treePathEq T.isTree _ _
          have hgv := congrArg (fun r : T.tree.Path x.fst x.snd => r.1.getVert 1) h1
          simp only [SimpleGraph.Walk.getVert_cons_succ,
            SimpleGraph.Walk.getVert_zero] at hgv
          exact absurd hgv hu
    · have hc : (⟨SimpleGraph.Walk.cons x.adj p,
          (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hnf⟩⟩ : T.tree.Path x.fst w) = q := hq _
      change x.snd ∈ q.1.support; rw [← hc]; simp
  have hpart : ∀ (x : T.tree.Dart) (w : T.V),
      (w ∈ btSide T x ↔ w ∉ btSide T x.symm) := fun x w => by
    refine ⟨fun h1 h2 => ?_, fun hn => ?_⟩
    · rcases (hmem x w).mp h1 with ⟨p₁, hp₁, hn₁⟩
      rcases (hmem x.symm w).mp h2 with ⟨p₂, hp₂, hn₂⟩
      have heq : (⟨SimpleGraph.Walk.cons x.adj p₁,
          (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp₁, hn₁⟩⟩ : T.tree.Path x.fst w) =
        ⟨p₂, hp₂⟩ := treePathEq T.isTree _ _
      have : x.snd ∈ p₂.support := by
        have hs0 : p₂.support = (SimpleGraph.Walk.cons x.adj p₁).support :=
          congrArg (fun r : T.tree.Path x.fst w => r.1.support) heq.symm
        rw [hs0]; simp
      exact hn₂ this
    · rcases treePathU T.isTree x.fst w with ⟨⟨p, hp⟩, _⟩
      by_cases hs : x.snd ∈ p.support
      · exact (hmem x w).mpr ⟨p.dropUntil x.snd hs, hp.dropUntil hs, fun hf => by
          have hnd := hp.support_nodup
          rw [← p.take_spec hs, SimpleGraph.Walk.support_append] at hnd
          have htk0 : ∀ {z : T.V} (q0 : T.tree.Walk x.fst z), x.snd = z →
              (q0.support ++ (p.dropUntil x.snd hs).support.tail).Nodup → False := by
            intro z q0 hxz hnd0; cases q0 with
            | nil => exact T.tree.ne_of_adj x.adj hxz.symm
            | cons ha r =>
              simp only [SimpleGraph.Walk.support_cons, List.cons_append, List.nodup_cons,
                List.mem_append] at hnd0
              exact hnd0.1 (Or.inr (by
                rw [← SimpleGraph.Walk.cons_tail_support] at hf
                exact (List.mem_cons.mp hf).resolve_left (T.tree.ne_of_adj x.adj)))
          exact htk0 (p.takeUntil x.snd hs) rfl hnd⟩
      · exact False.elim (hn ((hmem x.symm w).mpr ⟨p, hp, hs⟩))
  have hVcard : Fintype.card T.V = T.numEdges + 1 := by
    have ht := T.isTree.card_edgeFinset
    have hce : T.tree.edgeFinset.card = T.numEdges := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]; rfl
    omega
  have hself : d.snd ∈ btSide T d :=
    (hmem d d.snd).mpr ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp [T.tree.ne_of_adj d.adj]⟩
  have hpos : 1 ≤ btSub T d := by
    have : 1 ≤ (btSide T d).card := Finset.card_pos.mpr ⟨d.snd, hself⟩
    dsimp [btSub]; omega
  have hsum : btSub T d + btSub T d.symm = T.mult * T.numEdges + 1 := by
    have hc : (btSide T d).card + (btSide T d.symm).card = T.numEdges + 1 := by
      have : btSide T d.symm = Finset.univ.filter (fun w => w ∉ btSide T d) := by
        ext w; simp [hpart d w]
      have hfc : (Finset.univ.filter fun w : T.V => w ∈ btSide T d).card +
          (Finset.univ.filter fun w : T.V => w ∉ btSide T d).card =
          (Finset.univ : Finset T.V).card :=
        Finset.card_filter_add_card_filter_not (fun w : T.V => w ∈ btSide T d)
      have hfs : Finset.univ.filter (fun w : T.V => w ∈ btSide T d) = btSide T d := by ext; simp
      rw [← this, hfs] at hfc; rw [hfc, Finset.card_univ, hVcard]
    have hm1 := T.mult_pos
    have hex : (if T.vStar ∈ btSide T d then (T.mult - 1) * T.numEdges else 0) +
        (if T.vStar ∈ btSide T d.symm then (T.mult - 1) * T.numEdges else 0) =
        (T.mult - 1) * T.numEdges := by
      by_cases hs : T.vStar ∈ btSide T d
      · rw [if_pos hs, if_neg ((hpart d T.vStar).mp hs), add_zero]
      · rw [if_neg hs, if_pos (Classical.byContradiction fun h2 => hs ((hpart d T.vStar).mpr h2)),
          zero_add]
    have hme : (T.mult - 1) * T.numEdges + (T.numEdges + 1) = T.mult * T.numEdges + 1 := by
      have : (T.mult - 1 + 1) * T.numEdges = T.mult * T.numEdges := by
        rw [Nat.sub_add_cancel hm1]
      linarith [add_mul (T.mult - 1) 1 T.numEdges]
    dsimp only [btSub]; omega
  -- Neighbor decomposition around `v = d.snd`:
  let v := d.snd
  let nbrSide : {w : T.V // T.tree.Adj v w} → Finset T.V := fun w => btSide T ⟨(v, w.1), w.2⟩
  have hnbr_iff : ∀ (x : T.V), x ≠ v → ∃! w : {w : T.V // T.tree.Adj v w}, x ∈ nbrSide w :=
    fun x hxv => by
      rcases treePathU T.isTree v x with ⟨⟨p, hp⟩, _⟩
      cases p with
      | nil => exact absurd rfl hxv
      | cons ha q =>
        rcases (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp with ⟨hq, hnv⟩
        refine ⟨⟨_, ha⟩, (hmem _ x).mpr ⟨q, hq, hnv⟩, fun ⟨w', hw'⟩ hm' => Subtype.ext ?_⟩
        rcases (hmem _ x).mp hm' with ⟨q', hq', hnv'⟩
        have he := congrArg (fun r : T.tree.Path v x => r.1.getVert 1)
          (treePathEq T.isTree
            ⟨.cons hw' q', (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq', hnv'⟩⟩
            ⟨.cons ha q, (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, hnv⟩⟩)
        simpa using he
  have hnv_nbr : ∀ w, v ∉ nbrSide w := fun w h => by
    rcases (hmem _ v).mp h with ⟨q, _, hnv⟩; exact hnv q.end_mem_support
  have hsum_all : (∑ w : {w : T.V // T.tree.Adj v w}, (nbrSide w).card) = T.numEdges := by
    rw [← Finset.card_biUnion fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((hnbr_iff x fun hv => hnv_nbr w₁ (hv ▸ h1)).unique h1 h2)]
    have : Finset.univ.biUnion nbrSide = Finset.univ.erase v := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨w, hw⟩ => ⟨fun hv => hnv_nbr w (hv ▸ hw), trivial⟩,
        fun ⟨hne, _⟩ => let ⟨w, hw, _⟩ := hnbr_iff x hne; ⟨w, hw⟩⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hVcard]; omega
  let w₀ : {w : T.V // T.tree.Adj v w} := ⟨d.fst, d.adj.symm⟩
  have hw0_card : (btSide T d).card =
      1 + ∑ w ∈ Finset.univ.erase w₀, (nbrSide w).card := by
    have : (nbrSide w₀).card = (btSide T d.symm).card := rfl
    have hs := Finset.add_sum_erase Finset.univ (fun w => (nbrSide w).card) (Finset.mem_univ w₀)
    rw [hsum_all, this] at hs
    have hc : (btSide T d).card + (btSide T d.symm).card = T.numEdges + 1 := by
      have h1 : btSide T d.symm = Finset.univ.filter (fun x => x ∉ btSide T d) := by
        ext x; simp [hpart d x]
      have hfc : (Finset.univ.filter fun x : T.V => x ∈ btSide T d).card +
          (Finset.univ.filter fun x : T.V => x ∉ btSide T d).card =
          (Finset.univ : Finset T.V).card :=
        Finset.card_filter_add_card_filter_not (fun x : T.V => x ∈ btSide T d)
      have hfs : Finset.univ.filter (fun x : T.V => x ∈ btSide T d) = btSide T d := by ext; simp
      rw [← h1, hfs] at hfc; rw [hfc, Finset.card_univ, hVcard]
    omega
  have hval := btValency_spec T
  let dg := T.degree v
  have hdg : 0 < dg := (hval.2.1 v).2.1
  have hcyc_bij : ∀ (g : T.tree.Dart → ℕ),
      (∑ t : Fin dg, g ((T.nextDart)^[t.1] d.symm)) =
        ∑ w : {w : T.V // T.tree.Adj v w}, g ⟨(v, w.1), w.2⟩ := fun g =>
    Finset.sum_bij (fun t _ => ⟨((T.nextDart)^[t.1] d.symm).snd,
        by change T.tree.Adj d.symm.fst _
           rw [← (hval.2.2.1 d.symm t.1).1]; exact SimpleGraph.Dart.adj _⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ _ t₂ _ he => Fin.ext (by
        have hd : (T.nextDart)^[t₁.1] d.symm = (T.nextDart)^[t₂.1] d.symm :=
          SimpleGraph.Dart.ext _ _ (Prod.ext
            (((hval.2.2.1 d.symm t₁.1).1).trans ((hval.2.2.1 d.symm t₂.1).1).symm)
            (congrArg Subtype.val he))
        rcases le_total t₁.1 t₂.1 with hle | hle
        · have : dg ∣ t₂.1 - t₁.1 := ((hval.2.2.1 d.symm _).2).mp
            ((btNextEquiv T).injective.iterate t₁.1 (by
              change (T.nextDart)^[t₁.1] ((T.nextDart)^[t₂.1 - t₁.1] d.symm) =
                (T.nextDart)^[t₁.1] d.symm
              rw [← Function.iterate_add_apply, show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega]
              exact hd.symm))
          rcases eq_or_ne (t₂.1 - t₁.1) 0 with h0 | h0
          · omega
          · have := Nat.le_of_dvd (by omega) this; have := t₂.2; omega
        · have : dg ∣ t₁.1 - t₂.1 := ((hval.2.2.1 d.symm _).2).mp
            ((btNextEquiv T).injective.iterate t₂.1 (by
              change (T.nextDart)^[t₂.1] ((T.nextDart)^[t₁.1 - t₂.1] d.symm) =
                (T.nextDart)^[t₂.1] d.symm
              rw [← Function.iterate_add_apply, show t₂.1 + (t₁.1 - t₂.1) = t₁.1 by omega]
              exact hd))
          rcases eq_or_ne (t₁.1 - t₂.1) 0 with h0 | h0
          · omega
          · have := Nat.le_of_dvd (by omega) this; omega))
      (fun w _ => by
        let fn : Fin dg → {w : T.V // T.tree.Adj v w} := fun t =>
          ⟨((T.nextDart)^[t.1] d.symm).snd,
            by change T.tree.Adj d.symm.fst _
               rw [← (hval.2.2.1 d.symm t.1).1]; exact SimpleGraph.Dart.adj _⟩
        have hinj : Function.Injective fn := fun t₁ t₂ he => Fin.ext (by
          have hd : (T.nextDart)^[t₁.1] d.symm = (T.nextDart)^[t₂.1] d.symm :=
            SimpleGraph.Dart.ext _ _ (Prod.ext
              (((hval.2.2.1 d.symm t₁.1).1).trans ((hval.2.2.1 d.symm t₂.1).1).symm)
              (congrArg Subtype.val he))
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have := Nat.le_of_dvd (n := t₂.1 - t₁.1) (by omega) (((hval.2.2.1 d.symm _).2).mp
              ((btNextEquiv T).injective.iterate t₁.1 (by
                change (T.nextDart)^[t₁.1] ((T.nextDart)^[t₂.1 - t₁.1] d.symm) =
                  (T.nextDart)^[t₁.1] d.symm
                rw [← Function.iterate_add_apply, show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega]
                exact hd.symm)))
            have hlt2 : t₂.1 < T.degree d.symm.fst := t₂.2; omega
          · have := Nat.le_of_dvd (n := t₁.1 - t₂.1) (by omega) (((hval.2.2.1 d.symm _).2).mp
              ((btNextEquiv T).injective.iterate t₂.1 (by
                change (T.nextDart)^[t₂.1] ((T.nextDart)^[t₁.1 - t₂.1] d.symm) =
                  (T.nextDart)^[t₂.1] d.symm
                rw [← Function.iterate_add_apply, show t₂.1 + (t₁.1 - t₂.1) = t₁.1 by omega]
                exact hd)))
            have hlt1 : t₁.1 < T.degree d.symm.fst := t₁.2; omega)
        rcases ((Fintype.bijective_iff_injective_and_card fn).mpr
          ⟨hinj, Fintype.card_fin dg⟩).2 w with ⟨t, ht⟩
        exact ⟨t, Finset.mem_univ _, ht⟩)
      (fun t _ => congrArg g
        (SimpleGraph.Dart.ext _ _ (Prod.ext (hval.2.2.1 d.symm t.1).1 rfl)))
  have hsum_er : ∀ (g : T.tree.Dart → ℕ),
      (∑ k : Fin (dg - 1), g ((T.nextDart)^[k.1 + 1] d.symm)) =
        ∑ w ∈ Finset.univ.erase w₀, g ⟨(v, w.1), w.2⟩ := fun g => by
    have h1 := hcyc_bij g
    have hl : (∑ t : Fin dg, g ((T.nextDart)^[t.1] d.symm)) =
        g d.symm + ∑ k : Fin (dg - 1), g ((T.nextDart)^[k.1 + 1] d.symm) := by
      have hsp0 : ∀ (n : ℕ), 0 < n → (∑ t : Fin n, g ((T.nextDart)^[t.1] d.symm)) =
          g d.symm + ∑ k : Fin (n - 1), g ((T.nextDart)^[k.1 + 1] d.symm) := by
        rintro (_ | r) hp
        · exact absurd hp (Nat.lt_irrefl 0)
        · exact Fin.sum_univ_succ (fun t : Fin (r + 1) => g ((T.nextDart)^[t.1] d.symm))
      exact hsp0 dg hdg
    have hr := (Finset.add_sum_erase Finset.univ (fun w => g ⟨(v, w.1), w.2⟩)
      (Finset.mem_univ w₀)).symm
    have h0 : g d.symm = g ⟨(v, w₀.1), w₀.2⟩ := rfl
    omega
  refine ⟨hpos, hsum, ?_⟩
  by_cases hvs : v = T.vStar
  · -- `v = vStar`: `val v = m * dg`, `vStar ∉ nbrSide w` for all `w`, so `btSub = card`.
    have hsub_w : ∀ w : {w : T.V // T.tree.Adj v w}, btSub T ⟨(v, w.1), w.2⟩ = (nbrSide w).card :=
      fun w => by dsimp [btSub]; rw [if_neg (hvs ▸ hnv_nbr w), zero_add]
    have hvm : T.valency v = T.mult * dg := by
      dsimp only [BrauerTree.valency, BrauerTree.vertexMult, dg]; rw [if_pos hvs]
    have hper : ∀ q : ℕ, (∑ t : Fin dg, btSub T ((T.nextDart)^[q * dg + t.1] d.symm)) =
        T.numEdges := fun q => by
      have : ∀ t : Fin dg, (T.nextDart)^[q * dg + t.1] d.symm = (T.nextDart)^[t.1] d.symm :=
        fun t => by rw [add_comm, Function.iterate_add_apply,
          ((hval.2.2.1 d.symm _).2).mpr (dvd_mul_left dg q)]
      simp_rw [this, hcyc_bij (btSub T), hsub_w]; exact hsum_all
    have hfull : ∀ m' : ℕ, (∑ s : Fin (m' * dg), btSub T ((T.nextDart)^[s.1] d.symm)) =
        m' * T.numEdges := by
      intro m'; induction m' with
      | zero => exact (Finset.sum_eq_zero fun i _ =>
          Fin.elim0 (Fin.cast (Nat.zero_mul dg) i)).trans (Nat.zero_mul _).symm
      | succ m' ih =>
        have : (∑ s : Fin ((m' + 1) * dg), btSub T ((T.nextDart)^[s.1] d.symm)) =
            (∑ s : Fin (m' * dg), btSub T ((T.nextDart)^[s.1] d.symm)) +
            (∑ t : Fin dg, btSub T ((T.nextDart)^[m' * dg + t.1] d.symm)) := by
          rw [Nat.add_one_mul]; exact Fin.sum_univ_add _
        rw [this, ih, hper m', Nat.add_one_mul]
    have hsplit : btSub T d.symm +
        (∑ k : Fin (T.valency v - 1), btSub T ((T.nextDart)^[k.1 + 1] d.symm)) =
        T.mult * T.numEdges := by
      have h1 := hfull T.mult
      have hv1 : 1 ≤ T.valency v := (hval.2.1 v).2.2
      rw [← hvm] at h1
      have : (∑ s : Fin (T.valency v), btSub T ((T.nextDart)^[s.1] d.symm)) =
          btSub T d.symm +
            ∑ k : Fin (T.valency v - 1), btSub T ((T.nextDart)^[k.1 + 1] d.symm) := by
        have hsp0 : ∀ (n : ℕ), 1 ≤ n → (∑ s : Fin n, btSub T ((T.nextDart)^[s.1] d.symm)) =
            btSub T d.symm + ∑ k : Fin (n - 1), btSub T ((T.nextDart)^[k.1 + 1] d.symm) := by
          rintro (_ | r) hp
          · omega
          · exact Fin.sum_univ_succ _
        exact hsp0 (T.valency v) hv1
      omega
    dsimp only [v] at *; omega
  · -- `v ≠ vStar`: `val v = dg`, unique `w*` has `vStar ∈ nbrSide w*`, and `w* ≠ w₀ ↔
    -- vStar ∈ btSide d`.
    have hvm : T.valency v = dg := by
      dsimp only [BrauerTree.valency, BrauerTree.vertexMult, dg]; rw [if_neg hvs, one_mul]
    have hrhs : (∑ k : Fin (T.valency v - 1), btSub T ((T.nextDart)^[k.1 + 1] d.symm)) =
        ∑ w ∈ Finset.univ.erase w₀, btSub T ⟨(v, w.1), w.2⟩ := by
      rw [← hsum_er (btSub T)]
      exact (Fin.sum_congr' _ (by omega)).symm
    rw [hrhs]
    rcases hnbr_iff T.vStar (Ne.symm hvs) with ⟨ws, hws, hws_u⟩
    have hif : (∑ w ∈ Finset.univ.erase w₀,
        if T.vStar ∈ nbrSide w then (T.mult - 1) * T.numEdges else 0) =
        if T.vStar ∈ btSide T d then (T.mult - 1) * T.numEdges else 0 := by
      by_cases h0 : ws = w₀
      · subst h0
        have hns : ¬ T.vStar ∈ btSide T d := fun h => ((hpart d T.vStar).mp h) hws
        rw [if_neg hns]; exact Finset.sum_eq_zero fun w hw =>
          if_neg fun hm => (Finset.mem_erase.mp hw).1 (hws_u w hm)
      · have hs : T.vStar ∈ btSide T d := Classical.not_not.mp fun hn =>
          h0 (hws_u w₀ (Classical.byContradiction fun h2 => hn ((hpart d T.vStar).mpr h2))).symm
        rw [if_pos hs, Finset.sum_eq_single ws
          (fun w _ hne => if_neg fun hm => hne (hws_u w hm))
          (fun hn => absurd (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩) hn), if_pos hws]
    have hdef : ∀ z : T.tree.Dart, btSub T z =
        (if T.vStar ∈ btSide T z then (T.mult - 1) * T.numEdges else 0) + (btSide T z).card :=
      fun _ => rfl
    simp_rw [hdef]; rw [Finset.sum_add_distrib]
    change _ = 1 + ((∑ w ∈ Finset.univ.erase w₀, if T.vStar ∈ nbrSide w then _ else 0) +
      ∑ w ∈ Finset.univ.erase w₀, (nbrSide w).card)
    rw [hif, hw0_card]; omega

/-- Length of the leading run of letter `b` in a Boolean word. -/
def btLeadRun (b : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => if x == b then btLeadRun b xs + 1 else 0

/-- Length of the trailing run of letter `b` in a Boolean word. -/
def btTailRun (b : Bool) (bs : List Bool) : ℕ :=
  btLeadRun b bs.reverse

lemma btLeadRun_spec (b : Bool) (bs : List Bool) :
    ∃ hle : btLeadRun b bs ≤ bs.length,
    (∀ t (ht : t < btLeadRun b bs), bs[t]'(Nat.lt_of_lt_of_le ht hle) = b) ∧
    (∀ h : btLeadRun b bs < bs.length, bs[btLeadRun b bs]'h = !b) ∧
    bs = List.replicate (btLeadRun b bs) b ++ bs.drop (btLeadRun b bs) := by
  induction bs with
  | nil => simp [btLeadRun]
  | cons x xs ih =>
    rcases ih with ⟨hle, hall, hnx, heq⟩
    dsimp only [btLeadRun]
    by_cases hx : x = b
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.drop_succ_cons,
        List.replicate_succ, List.cons_append]
      exact ⟨by omega, fun t ht => by cases t with | zero => rfl | succ t =>
        exact hall t (by omega),
        fun h => hnx (Nat.lt_of_succ_lt_succ h), congrArg (x :: ·) heq⟩
    · have hxb : x = !b := by cases x <;> cases b <;> first | rfl | exact absurd rfl hx
      have hne : (x == b) = false := beq_false_of_ne hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, List.replicate_zero,
        List.drop_zero, List.nil_append]
      exact ⟨trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => hxb, trivial⟩

lemma btTailRun_spec (b : Bool) (bs : List Bool) :
    let k := btTailRun b bs
    ∃ hle : k ≤ bs.length,
    (∀ t (ht : t < k), bs[bs.length - k + t]'(by omega) = b) ∧
    (∀ h : k < bs.length, bs[bs.length - 1 - k]'(by omega) = !b) ∧
    bs = bs.take (bs.length - k) ++ List.replicate k b := by
  rcases btLeadRun_spec b bs.reverse with ⟨hle, hall, hnx, heq⟩
  simp only [List.length_reverse] at hle hall hnx
  refine ⟨hle, fun t ht => ?_, fun h => ?_, ?_⟩
  · have htr : btLeadRun b bs.reverse = btTailRun b bs := rfl
    rw [htr] at hle
    have h0 := hall (btTailRun b bs - 1 - t) (by rw [htr]; omega)
    rw [List.getElem_reverse] at h0
    exact (getElem_congr_idx (by omega)).trans h0
  · have := hnx h; rw [List.getElem_reverse] at this; exact this
  · have h0 := congrArg List.reverse heq
    rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate,
      List.reverse_drop, List.reverse_reverse, List.length_reverse] at h0
    exact h0

/-- Mouth string at level `0` of the stable tube starting at dart `d`. -/
def btMouth (T : BrauerTree) (d : T.tree.Dart) : BTStr T :=
  (d, List.replicate (T.valency d.fst - 1) false)

/-- Hook/cohook upward-right transition on canonical Brauer tree strings. -/
def btRightUp (T : BrauerTree) (s : BTStr T) : Option (BTStr T) :=
  let kt := btTailRun true s.2
  let dn := btDarts T s.1 s.2 s.2.length
  if kt + 1 < T.valency dn.snd then
    let d₁ := btStep T dn true
    some (s.1, s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)
  else if kt = s.2.length then none
  else some (s.1, s.2.take (s.2.length - 1 - kt))

/-- Hook/cohook downward-left transition on canonical Brauer tree strings. -/
def btLeftDown (T : BrauerTree) (s : BTStr T) : Option (BTStr T) :=
  let kf := btLeadRun false s.2
  if kf + 1 = T.valency s.1.fst then
    if kf = s.2.length then none
    else some (btDarts T s.1 s.2 (kf + 1), s.2.drop (kf + 1))
  else
    let dp := btStepInv T s.1 false
    let v₁ := T.valency dp.snd
    some ((fun x => btStepInv T x true)^[v₁ - 1] dp,
      List.replicate (v₁ - 1) true ++ false :: s.2)

/-- String realizing the radical `rad P_e` of the projective module at dart `d`. -/
def btRadP (T : BrauerTree) (d : T.tree.Dart) : BTStr T :=
  (btPrev T d, List.replicate (T.valency d.fst - 1) false ++
    List.replicate (T.valency d.snd - 1) true)

/-- String realizing the heart quotient `P_e / soc P_e` at dart `d`. -/
def btTopP (T : BrauerTree) (d : T.tree.Dart) : BTStr T :=
  ((fun x => btStepInv T x true)^[T.valency d.snd - 1] d,
    List.replicate (T.valency d.snd - 1) true ++ List.replicate (T.valency d.fst - 1) false)

/-- Iterated `k`-step upward-right transition on canonical Brauer tree strings. -/
def btRUIter (T : BrauerTree) : ℕ → BTStr T → Option (BTStr T)
  | 0, s => some s
  | k + 1, s => match btRightUp T s with | none => none | some s' => btRUIter T k s'

private lemma btRUIter_add (T : BrauerTree) (a b : ℕ) (s : BTStr T) :
    btRUIter T (a + b) s =
      match btRUIter T a s with | none => none | some s' => btRUIter T b s' := by
  induction a generalizing s with
  | zero => simp [btRUIter]
  | succ a ih =>
    rw [Nat.succ_add]; dsimp only [btRUIter]
    cases btRightUp T s with | none => rfl | some s' => exact ih s'

lemma btValid_rightUp (T : BrauerTree) {s s' : BTStr T} (hs : btValid T s)
    (hru : btRightUp T s = some s') : btValid T s' := by
  rcases btDarts_basic T with ⟨_, hd_step, hd_ap1, hd_ap2, _⟩
  have hval := btValency_spec T
  have hrun_same : ∀ (d₀ : T.tree.Dart) (bs : List Bool) (p r : ℕ) (b : Bool),
      ∀ (hle : p + r ≤ bs.length), (∀ t (ht : t < r), bs[p + t]'(by omega) = b) →
      btRunVert T (btDarts T d₀ bs (p + r)) b = btRunVert T (btDarts T d₀ bs p) b := by
    intro d₀ bs p r b; induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro hle hf
      rw [show p + (r + 1) = p + r + 1 by omega, hd_step _ _ _ (by omega), hf r (by omega),
        btRunVert_step]
      exact ih (by omega) fun t ht => hf t (by omega)
  dsimp only [btRightUp] at hru
  set kt := btTailRun true s.2; set dn := btDarts T s.1 s.2 s.2.length
  rcases btTailRun_spec true s.2 with ⟨hkt_le, hkt_all, hkt_nx, _⟩
  by_cases hlt : kt + 1 < T.valency dn.snd
  · rw [if_pos hlt] at hru
    injection hru with hru; subst hru; refine ⟨hs.1, fun p r b hr hpr hall => ?_⟩
    dsimp only at hpr hall
    set d₁ := btStep T dn true
    have hlen : (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false).length =
        s.2.length + 1 + (T.valency d₁.fst - 1) := by simp; omega
    by_cases hp1 : p + r ≤ s.2.length
    · rw [hd_ap1 _ _ _ _ (by omega)]
      exact hs.2 p r b hr hp1 fun t ht => by
        have := hall t ht; rwa [List.getElem_append_left (by omega)] at this
    · cases b
      · have hpg : s.2.length + 1 ≤ p := by
          by_contra hlt'
          have h0 := hall (s.2.length - p) (by omega)
          have h1 : (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)[s.2.length]'
              (by rw [hlen]; omega) = false := by
            simpa only [show p + (s.2.length - p) = s.2.length by omega] using h0
          rw [List.getElem_append_right le_rfl] at h1; simp at h1
        have hrr : r ≤ T.valency d₁.fst - 1 := by omega
        have hdf : (btDarts T s.1 (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)
            p).fst = d₁.fst := by
          have := hrun_same s.1 (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)
            (s.2.length + 1) (p - (s.2.length + 1)) false (by omega) fun t ht => by
              rw [List.getElem_append_right (by omega)]
              have h1 : s.2.length + 1 + t - s.2.length = t + 1 := by omega
              simp only [h1, List.getElem_cons_succ, List.getElem_replicate]
          rw [show s.2.length + 1 + (p - (s.2.length + 1)) = p by omega] at this
          have hd1 : btDarts T s.1 (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)
              (s.2.length + 1) = d₁ := by
            simpa [btDarts] using hd_ap2 s.1 s.2
              (true :: List.replicate (T.valency d₁.fst - 1) false) 1
          simpa [btRunVert, hd1] using this
        simp only [btRunVert, Bool.false_eq_true, ↓reduceIte]; rw [hdf]
        have := (hval.2.1 d₁.fst).2.2; omega
      · have hpe : p + r = s.2.length + 1 := by
          by_contra hne; have h0 := hall (s.2.length + 1 - p) (by omega)
          have hple : p ≤ s.2.length + 1 := by
            by_contra hgt
            have h00 : (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)[p]'
                (by rw [hlen] at hpr ⊢; omega) = true :=
              (getElem_congr_idx (add_zero p).symm).trans (hall 0 hr)
            rw [List.getElem_append_right (by omega)] at h00
            obtain ⟨m, hm⟩ : ∃ m, p - s.2.length = m + 1 := ⟨p - s.2.length - 1, by omega⟩
            simp only [hm, List.getElem_cons_succ, List.getElem_replicate] at h00
            cases h00
          have h1 : (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)[s.2.length + 1]'
              (by rw [hlen] at hpr ⊢; omega) = true :=
            (getElem_congr_idx (Nat.add_sub_of_le hple).symm).trans h0
          rw [List.getElem_append_right (by omega)] at h1
          simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ,
            List.getElem_replicate] at h1; cases h1
        have hpge : s.2.length - kt ≤ p := by
          by_contra hlt'; have hkn : kt < s.2.length := by omega
          have h0 := hall (s.2.length - 1 - kt - p) (by omega)
          have h1 : (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)[
              s.2.length - 1 - kt]'(by rw [hlen]; omega) = true :=
            (getElem_congr_idx (by
              have := (hval.2.1 d₁.fst).2.2; dsimp only [kt, d₁] at *; omega)).trans h0
          rw [List.getElem_append_left (by omega), hkt_nx hkn] at h1; cases h1
        have hds : (btDarts T s.1 (s.2 ++ true :: List.replicate (T.valency d₁.fst - 1) false)
            p).snd = dn.snd := by
          rw [hd_ap1 _ _ _ _ (by omega)]
          have := hrun_same s.1 s.2 p (s.2.length - p) true (by omega) fun t ht => by
            convert hkt_all (p + t - (s.2.length - kt)) (by omega) using 2; omega
          rw [show p + (s.2.length - p) = s.2.length by omega] at this
          exact this.symm
        simp only [btRunVert, ↓reduceIte]; rw [hds]; omega
  · rw [if_neg hlt] at hru
    by_cases hke : kt = s.2.length
    · rw [if_pos hke] at hru; cases hru
    rw [if_neg hke] at hru
    injection hru with hru; subst hru; refine ⟨hs.1, fun p r b hr hpr hall => ?_⟩
    dsimp only at hpr hall
    have htk : (s.2.take (s.2.length - 1 - kt)).length = s.2.length - 1 - kt :=
      List.length_take_of_le (by omega)
    have hda : ∀ q ≤ s.2.length - 1 - kt,
        btDarts T s.1 (s.2.take (s.2.length - 1 - kt)) q = btDarts T s.1 s.2 q := fun q hq => by
      conv_rhs => rw [← List.take_append_drop (s.2.length - 1 - kt) s.2]
      rw [hd_ap1 _ _ _ _ (by omega)]
    rw [hda p (by omega)]
    exact hs.2 p r b hr (by omega) fun t ht => by
      have := hall t ht; rwa [List.getElem_take] at this

/-- The 15-line subtree fill/drain lemma: starting at any valid `(d₀, pfx)` with no trailing `true`
and final dart `dn`, `btRightUp` runs for `btSub T dn - 1` steps producing
`(d₀, pfx ++ replicate (val dn.snd - 1) true)`. -/
private lemma btRightUp_fill (T : BrauerTree) :
    ∀ (N : ℕ) (d₀ : T.tree.Dart) (pfx : List Bool),
      btValid T (d₀, pfx) → btTailRun true pfx = 0 →
      btSub T (btDarts T d₀ pfx pfx.length) ≤ N →
      btRUIter T (btSub T (btDarts T d₀ pfx pfx.length) - 1) (d₀, pfx) =
        some (d₀, pfx ++ List.replicate
          (T.valency (btDarts T d₀ pfx pfx.length).snd - 1) true) := by
  rcases btDarts_basic T with ⟨_, hd_step, _, hd_ap2, hd_rep⟩
  have hval := btValency_spec T
  have hstepT : ∀ (d : T.tree.Dart) (k : ℕ),
      ((fun x => btStep T x true)^[k] d).symm = (T.nextDart)^[k] d.symm := by
    intro d k; induction k generalizing d with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
      simp [btStep]
  have hstepF : ∀ (d : T.tree.Dart) (k : ℕ),
      (fun x => btStep T x false)^[k] d = (btPrev T)^[k] d := by
    intro d k; induction k generalizing d with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have hprev_sub : ∀ (d : T.tree.Dart) (r : ℕ), r ≤ T.valency d.fst - 1 →
      (btPrev T)^[r] d = (T.nextDart)^[T.valency d.fst - r] d.symm.symm := fun d r hr => by
    have hi : ∀ k x, (T.nextDart)^[k] ((btPrev T)^[k] x) = x := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          btNext_prev, ih]
    apply (btNextEquiv T).injective.iterate r
    change (T.nextDart)^[r] ((btPrev T)^[r] d) =
      (T.nextDart)^[r] ((T.nextDart)^[T.valency d.fst - r] d.symm.symm)
    rw [SimpleGraph.Dart.symm_symm, hi, ← Function.iterate_add_apply,
      show r + (T.valency d.fst - r) = T.valency d.fst by
        have := (hval.2.1 d.fst).2.2; omega, (hval.2.2.2 d).1]
  intro N; induction N with
  | zero => intro d₀ pfx _ _ h; have := (btSub_spec T (btDarts T d₀ pfx pfx.length)).1; omega
  | succ N ih =>
    intro d₀ pfx hv hkt0 hle
    set dn := btDarts T d₀ pfx pfx.length
    rcases btSub_spec T dn with ⟨hpos, _, hrec⟩
    -- Drain lemma for any `False`-run whose sub-darts each have `btSub ≤ N`:
    have hdrain : ∀ (m : ℕ) (base : List Bool),
        let db := btDarts T d₀ base base.length
        m ≤ T.valency db.fst - 1 →
        btValid T (d₀, base ++ List.replicate m false) →
        (∀ r : Fin m, btSub T ((btPrev T)^[r.1 + 1] db) ≤ N) →
        btRUIter T (∑ r : Fin m, btSub T ((btPrev T)^[r.1 + 1] db))
          (d₀, base ++ List.replicate m false) = some (d₀, base) := by
      intro m; induction m with
      | zero => intro base _ _ _; simp [btRUIter]
      | succ m ihm =>
        intro base db hm hvm hsub
        let pfx' := base ++ List.replicate m false ++ [false]
        have heq_l : base ++ List.replicate (m + 1) false = pfx' := by
          simp [pfx', List.replicate_succ', List.append_assoc]
        have hdn' : btDarts T d₀ pfx' pfx'.length = (btPrev T)^[m + 1] db := by
          have : pfx' = base ++ List.replicate (m + 1) false := heq_l.symm
          rw [this, List.length_append, hd_ap2, List.length_replicate, hd_rep, hstepF]
        have hkt' : btTailRun true pfx' = 0 := by simp [pfx', btTailRun, btLeadRun]
        have hsub_m : btSub T (btDarts T d₀ pfx' pfx'.length) ≤ N := by
          rw [hdn']; exact hsub ⟨m, Nat.lt_succ_self m⟩
        have hpos_m := (btSub_spec T (btDarts T d₀ pfx' pfx'.length)).1
        have hfill := ih d₀ pfx' (heq_l ▸ hvm) hkt' hsub_m
        set dm := btDarts T d₀ pfx' pfx'.length
        set s_end : BTStr T := (d₀, pfx' ++ List.replicate (T.valency dm.snd - 1) true)
        have h1 : btRightUp T s_end = some (d₀, base ++ List.replicate m false) := by
          have hkt_e : btTailRun true s_end.2 = T.valency dm.snd - 1 := by
            have hrt : ∀ (r : ℕ) (xs : List Bool),
                btLeadRun true (List.replicate r true ++ false :: xs) = r := by
              intro r xs; induction r with
              | zero => rfl
              | succ r ihr => simp only [List.replicate_succ, List.cons_append, btLeadRun,
                  beq_self_eq_true, ↓reduceIte, ihr]
            simpa only [s_end, pfx', btTailRun, List.reverse_append, List.reverse_replicate,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using
              hrt (T.valency dm.snd - 1) (base ++ List.replicate m false).reverse
          have hdn_e : (btDarts T d₀ s_end.2 s_end.2.length).snd = dm.snd := by
            dsimp only [s_end]; rw [List.length_append, hd_ap2, List.length_replicate, hd_rep]
            have : ∀ k (x : T.tree.Dart), ((fun y => btStep T y true)^[k] x).snd = x.snd := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ihk => intro x; rw [Function.iterate_succ_apply', btStep]; exact ihk x
            exact this _ dm
          have hv1 := (hval.2.1 dm.snd).2.2
          dsimp only [btRightUp]; rw [hkt_e, hdn_e, if_neg (by omega),
            if_neg (by simp only [s_end, pfx', List.length_append, List.length_replicate,
              List.length_singleton]; omega)]
          congr 2
          have htk_eq : s_end.2.length - 1 - (T.valency dm.snd - 1) =
              (base ++ List.replicate m false).length := by
            simp only [s_end, pfx', List.length_append, List.length_replicate,
              List.length_singleton]; omega
          rw [htk_eq]; dsimp only [s_end, pfx']; rw [List.append_assoc, List.take_left]
        have hsum_s : (∑ r : Fin (m + 1), btSub T ((btPrev T)^[r.1 + 1] db)) =
            ((btSub T dm - 1) + 1) + ∑ r : Fin m, btSub T ((btPrev T)^[r.1 + 1] db) := by
          rw [Fin.sum_univ_castSucc, hdn', show btSub T ((btPrev T)^[m + 1] db) - 1 + 1 =
            btSub T ((btPrev T)^[m + 1] db) by rw [← hdn']; omega, add_comm]; rfl
        rw [heq_l, hsum_s, btRUIter_add, btRUIter_add, hfill]
        dsimp only [btRUIter]; rw [h1]
        exact ihm base (by dsimp only [db] at hm; omega) (by
          have hv_end : btValid T s_end := by
            have : ∀ k s₁ s₂, btValid T s₁ → btRUIter T k s₁ = some s₂ → btValid T s₂ := by
              intro k; induction k with
              | zero => intro _ _ h e; injection e with e; exact e ▸ h
              | succ k ihk =>
                intro s₁ s₂ h e; dsimp [btRUIter] at e
                cases hr : btRightUp T s₁ with
                | none => rw [hr] at e; cases e
                | some sm => rw [hr] at e; exact ihk sm s₂ (btValid_rightUp T h hr) e
            exact this _ _ _ (heq_l ▸ hvm) hfill
          exact btValid_rightUp T hv_end h1)
          (fun r => hsub r.castSucc)
    -- Step `j = 0, ..., val dn.snd - 1` appending one `true` and draining its `false` run:
    let v₁ := T.valency dn.snd
    have hchild_lt : ∀ k : Fin (v₁ - 1),
        btSub T ((T.nextDart)^[k.1 + 1] dn.symm) ≤ N := fun k => by
      have hk_le : btSub T ((T.nextDart)^[k.1 + 1] dn.symm) ≤
          ∑ t : Fin (v₁ - 1), btSub T ((T.nextDart)^[t.1 + 1] dn.symm) :=
        Finset.single_le_sum (f := fun t : Fin (v₁ - 1) =>
          btSub T ((T.nextDart)^[t.1 + 1] dn.symm))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      dsimp only [v₁] at hk_le; omega
    have hloop : ∀ j : ℕ, (hj : j ≤ v₁ - 1) →
        btRUIter T (∑ k : Fin j, btSub T ((T.nextDart)^[k.1 + 1] dn.symm)) (d₀, pfx) =
          some (d₀, pfx ++ List.replicate j true) ∧
        btValid T (d₀, pfx ++ List.replicate j true) := by
      intro j; induction j with
      | zero => exact fun _ => ⟨by simp [btRUIter], by simpa using hv⟩
      | succ j ihj =>
        intro hj
        rcases ihj (by omega) with ⟨hit, hvj⟩
        set sj : BTStr T := (d₀, pfx ++ List.replicate j true)
        have hkt_j : btTailRun true sj.2 = j := by
          have : ∀ r, btLeadRun true (List.replicate r true ++ pfx.reverse) = r := by
            intro r; induction r with
            | zero => exact hkt0
            | succ r ihr => simp [List.replicate_succ, btLeadRun, ihr]
          simpa [sj, btTailRun, List.reverse_append] using this j
        have hdj_symm : (btDarts T d₀ sj.2 sj.2.length).symm = (T.nextDart)^[j] dn.symm := by
          dsimp [sj]; rw [List.length_append, hd_ap2, List.length_replicate, hd_rep, hstepT]
        have hdj_snd : (btDarts T d₀ sj.2 sj.2.length).snd = dn.snd := by
          change (btDarts T d₀ sj.2 sj.2.length).symm.fst = dn.symm.fst
          rw [hdj_symm]; exact (hval.2.2.1 dn.symm j).1
        set dj1 := btStep T (btDarts T d₀ sj.2 sj.2.length) true
        have hdj1_symm : dj1.symm = (T.nextDart)^[j + 1] dn.symm := by
          simp [dj1, btStep, hdj_symm, Function.iterate_succ_apply']
        have hru_j : btRightUp T sj =
            some (d₀, (pfx ++ List.replicate (j + 1) true) ++
              List.replicate (T.valency dj1.fst - 1) false) := by
          dsimp only [btRightUp]; rw [hkt_j, hdj_snd, if_pos (by
            have := (hval.2.1 dn.snd).2.2; omega)]
          congr 1; simp [sj, dj1, List.replicate_succ', List.append_assoc]
        have hv_add : btValid T (d₀, (pfx ++ List.replicate (j + 1) true) ++
            List.replicate (T.valency dj1.fst - 1) false) := btValid_rightUp T hvj hru_j
        have hdb : btDarts T d₀ (pfx ++ List.replicate (j + 1) true)
            (pfx ++ List.replicate (j + 1) true).length = dj1 := by
          rw [List.length_append, hd_ap2, List.length_replicate, hd_rep,
            Function.iterate_succ_apply']
          congr 1; dsimp [sj]; rw [List.length_append, hd_ap2, List.length_replicate, hd_rep]
        have hsum_d : 1 + (∑ r : Fin (T.valency dj1.fst - 1),
            btSub T ((btPrev T)^[r.1 + 1] dj1)) = btSub T dj1.symm := by
          have hrc := (btSub_spec T dj1.symm).2.2
          have hss : dj1.symm.snd = dj1.fst := rfl
          have hbij : (∑ r : Fin (T.valency dj1.fst - 1), btSub T ((btPrev T)^[r.1 + 1] dj1)) =
              ∑ k : Fin (T.valency dj1.symm.snd - 1),
                btSub T ((T.nextDart)^[k.1 + 1] dj1.symm.symm) := by
            let rev : Fin (T.valency dj1.fst - 1) ≃ Fin (T.valency dj1.fst - 1) :=
              { toFun := fun r => ⟨T.valency dj1.fst - 2 - r.1, by omega⟩
                invFun := fun r => ⟨T.valency dj1.fst - 2 - r.1, by omega⟩
                left_inv := fun r => Fin.ext (by dsimp; omega)
                right_inv := fun r => Fin.ext (by dsimp; omega) }
            change _ = ∑ k : Fin (T.valency dj1.fst - 1),
              btSub T ((T.nextDart)^[k.1 + 1] dj1)
            rw [← Equiv.sum_comp rev]; refine Finset.sum_congr rfl fun r _ => congrArg (btSub T) ?_
            have hi : ∀ k x, (T.nextDart)^[k] ((btPrev T)^[k] x) = x := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ihk => intro x; rw [Function.iterate_succ_apply,
                  Function.iterate_succ_apply', btNext_prev, ihk]
            apply (btNextEquiv T).injective.iterate ((rev r).1 + 1)
            change (T.nextDart)^[(rev r).1 + 1] _ = (T.nextDart)^[(rev r).1 + 1] _
            rw [hi, ← Function.iterate_add_apply,
              show (rev r).1 + 1 + (r.1 + 1) = T.valency dj1.fst by
                dsimp [rev]; have := r.2; omega, (hval.2.2.2 dj1).1]
          rw [hbij]; exact hrc.symm
        have hdj1_le : btSub T dj1.symm ≤ N := by
          rw [hdj1_symm]; exact hchild_lt ⟨j, hj⟩
        have hdr := hdrain (T.valency dj1.fst - 1) (pfx ++ List.replicate (j + 1) true)
          (by rw [hdb]) hv_add (fun r => by
            rw [hdb]
            have := Finset.single_le_sum (f := fun t : Fin (T.valency dj1.fst - 1) =>
              btSub T ((btPrev T)^[t.1 + 1] dj1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega)
        have hstep_all : btRUIter T (btSub T ((T.nextDart)^[j + 1] dn.symm)) sj =
            some (d₀, pfx ++ List.replicate (j + 1) true) := by
          rw [← hdj1_symm, ← hsum_d, btRUIter_add]
          dsimp only [btRUIter]; rw [hru_j]; rw [hdb] at hdr; exact hdr
        have hsplit : (∑ k : Fin (j + 1), btSub T ((T.nextDart)^[k.1 + 1] dn.symm)) =
            (∑ k : Fin j, btSub T ((T.nextDart)^[k.1 + 1] dn.symm)) +
              btSub T ((T.nextDart)^[j + 1] dn.symm) := Fin.sum_univ_castSucc _
        rw [hsplit, btRUIter_add, hit]; refine ⟨hstep_all, ?_⟩
        have : ∀ k s₁ s₂, btValid T s₁ → btRUIter T k s₁ = some s₂ → btValid T s₂ := by
          intro k; induction k with
          | zero => intro _ _ h e; injection e with e; exact e ▸ h
          | succ k ihk =>
            intro s₁ s₂ h e; dsimp [btRUIter] at e
            cases hr : btRightUp T s₁ with
            | none => rw [hr] at e; cases e
            | some sm => rw [hr] at e; exact ihk sm s₂ (btValid_rightUp T h hr) e
        exact this _ _ _ hvj hstep_all
    have hfin := (hloop (v₁ - 1) le_rfl).1
    rwa [show btSub T dn - 1 = ∑ k : Fin (v₁ - 1), btSub T ((T.nextDart)^[k.1 + 1] dn.symm)
      by dsimp only [v₁]; omega]

/-- Complete `e × (m * e)` tube `btW T i l` of valid canonical strings of a Brauer tree `T`. -/
noncomputable def btW (T : BrauerTree) (i : Fin T.numEdges)
    (l : Fin (T.mult * T.numEdges)) : BTStr T :=
  match btRUIter T l.1 (btMouth T (btD0s T i)) with
  | some s => s
  | none => btMouth T (btD0s T i)

lemma btW_spec (T : BrauerTree) :
    let e := T.numEdges; let h := T.mult * e
    let he : 0 < e := (btValency_spec T).1
    let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
    (0 < h) ∧
    (∀ i l, btValid T (btW T i l)) ∧
    (∀ (i : Fin e) (l : Fin h) (hl : l.1 + 1 < h),
      btRightUp T (btW T i l) = some (btW T i ⟨l.1 + 1, hl⟩)) ∧
    (∀ (i : Fin e) (l : Fin h), l.1 + 1 = h → btRightUp T (btW T i l) = none ∧
      btW T i l = (btD0s T i,
        List.replicate (T.valency (btD0s T i).snd - 1) true)) ∧
    (∀ (i : Fin e) (l : Fin h), l.1 = 0 → btW T i l = btMouth T (btD0s T i) ∧
      btLeftDown T (btW T i l) = none) ∧
    (∀ (i : Fin e) (l : Fin h), 0 < l.1 →
      btLeftDown T (btW T i l) = some (btW T (sh i)
        ⟨l.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩)) ∧
    (∀ u₁ u₂ : Fin e × Fin h, btW T u₁.1 u₁.2 = btW T u₂.1 u₂.2 → u₁ = u₂) ∧
    (∀ j : Fin e, ∃! u : Fin e × Fin h, btW T u.1 u.2 = btRadP T (btD0s T j)) ∧
    (∀ (j : Fin e) (u : Fin e × Fin h), btW T u.1 u.2 = btRadP T (btD0s T j) →
      btW T (sh u.1) u.2 = btTopP T (btD0s T j)) := by
  let _ := T.instFintype; let _ := T.instDecidableEq; let _ := T.instDecidableRel
  have hval := btValency_spec T
  let e := T.numEdges; let h := T.mult * e
  have he : 0 < e := hval.1; have hh : 0 < h := Nat.mul_pos T.mult_pos he
  let sh : Fin e → Fin e := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩
  rcases btD0s_spec T with ⟨hd0_col, _, _, hd0_step, _⟩
  let d0p : Fin e → T.tree.Dart := btD0s T
  have hd0p_col : ∀ i, btColor T (d0p i).fst = false := fun i => hd0_col i
  have hd0p_step : ∀ i, btStep T (T.nextDart (d0p i)) true = d0p (sh i) := fun i => hd0_step i
  rcases btDarts_basic T with ⟨_, hd_step, _, hd_ap2, hd_rep⟩
  have hmouth_v : ∀ d : T.tree.Dart, btColor T d.fst = false → btValid T (btMouth T d) :=
    fun d hc => ⟨hc, fun p r b hr hpr hall => by
      have hb : b = false := by
        simpa [btMouth] using (hall 0 hr).symm
      subst hb
      have hdf : (btDarts T d (btMouth T d).2 p).fst = d.fst := by
        have : ∀ q (hq : q ≤ (btMouth T d).2.length), (btDarts T d (btMouth T d).2 q).fst = d.fst :=
          by intro q; induction q with
             | zero => intro _; simp [btDarts]
             | succ q ih => intro hq; rw [hd_step _ _ _ (by omega)]
                            have : (btMouth T d).2[q]'(by omega) = false := by simp [btMouth]
                            rw [this]; exact ih (by omega)
        exact this p (by omega)
      change r < T.valency (btDarts T d (btMouth T d).2 p).fst; rw [hdf]
      dsimp only [btMouth] at hpr; rw [List.length_replicate] at hpr
      have := (hval.2.1 d.fst).2.2; omega⟩
  -- Every mouth `(d, false^{v₀ - 1})` drains in `btSub d.symm - 1` steps to `(d, [])`,
  -- then fills in `btSub d - 1` steps to `(d, true^{v₁ - 1})`, totalling `h - 1` steps.
  have horbit : ∀ d : T.tree.Dart, btColor T d.fst = false →
      btRUIter T (btSub T d.symm - 1) (btMouth T d) = some (d, []) ∧
      btRUIter T (h - 1) (btMouth T d) =
        some (d, List.replicate (T.valency d.snd - 1) true) ∧
      btRUIter T (btSub T (T.nextDart d) - 1) (btMouth T d) =
        some (btRadP T (T.nextDart d)) := fun d hc => by
    have hv0 := (hval.2.1 d.fst).2.2
    have hdrain0 : ∀ m : ℕ, m ≤ T.valency d.fst - 1 →
        btRUIter T (∑ r : Fin m, btSub T ((btPrev T)^[r.1 + 1] d))
          (d, List.replicate m false) = some (d, []) := by
      intro m; induction m with
      | zero => intro _; simp [btRUIter]
      | succ m ihm =>
        intro hm
        have hvm : btValid T (d, List.replicate (m + 1) false) := ⟨hc, fun p r b hr hpr hall => by
          have hb : b = false := by simpa using (hall 0 hr).symm
          subst hb
          have hdf : (btDarts T d (List.replicate (m + 1) false) p).fst = d.fst := by
            have : ∀ q ≤ m + 1, (btDarts T d (List.replicate (m + 1) false) q).fst = d.fst := by
              intro q; induction q with
              | zero => intro _; simp [btDarts]
              | succ q ih =>
                intro hq; rw [hd_step _ _ _ (by simp; omega), List.getElem_replicate]
                exact ih (by omega)
            exact this p (by simp at hpr; omega)
          simp only [btRunVert, Bool.false_eq_true, ↓reduceIte]; rw [hdf]
          simp at hpr; omega⟩
        have hkt0 : btTailRun true (List.replicate (m + 1) false) = 0 := by
          rw [btTailRun, List.reverse_replicate, List.replicate_succ]; rfl
        set dm := btDarts T d (List.replicate (m + 1) false) (m + 1)
        have hdm : dm = (btPrev T)^[m + 1] d := by
          dsimp [dm]; rw [hd_rep]
          have : ∀ k x, (fun y => btStep T y false)^[k] x = (btPrev T)^[k] x := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
          exact this _ d
        have hf := btRightUp_fill T (btSub T dm) d (List.replicate (m + 1) false) hvm hkt0
          (by simp [dm])
        simp only [List.length_replicate] at hf
        have h1 : btRightUp T (d, List.replicate (m + 1) false ++
            List.replicate (T.valency dm.snd - 1) true) = some (d, List.replicate m false) := by
          have hkt : btTailRun true (List.replicate (m + 1) false ++
              List.replicate (T.valency dm.snd - 1) true) = T.valency dm.snd - 1 := by
            have : ∀ k, btLeadRun true (List.replicate k true ++
                List.replicate (m + 1) false) = k := by
              intro k; induction k with
              | zero => rw [List.replicate_zero, List.nil_append, List.replicate_succ]; rfl
              | succ k ih =>
                rw [List.replicate_succ, List.cons_append, btLeadRun]
                simp only [beq_self_eq_true, ↓reduceIte, ih]
            simpa [btTailRun, List.reverse_append] using this (T.valency dm.snd - 1)
          have hds : (btDarts T d (List.replicate (m + 1) false ++
              List.replicate (T.valency dm.snd - 1) true)
              (m + 1 + (T.valency dm.snd - 1))).snd = dm.snd := by
            have hml : (List.replicate (m + 1) false).length = m + 1 := List.length_replicate
            have ha0 := hd_ap2 d (List.replicate (m + 1) false)
              (List.replicate (T.valency dm.snd - 1) true) (T.valency dm.snd - 1)
            rw [hml] at ha0; rw [ha0, hd_rep]
            have : ∀ k (x : T.tree.Dart), ((fun y => btStep T y true)^[k] x).snd = x.snd := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ih => intro x; rw [Function.iterate_succ_apply', btStep]; exact ih x
            exact this _ dm
          have := (hval.2.1 dm.snd).2.2
          dsimp only [btRightUp]; simp only [hkt, List.length_append, List.length_replicate, hds]
          rw [if_neg (by omega), if_neg (by omega)]; congr 1
          rw [show m + 1 + (T.valency dm.snd - 1) - 1 - (T.valency dm.snd - 1) = m by omega,
            List.take_append_of_le_length (by simp), List.take_replicate,
              Nat.min_eq_left (by omega)]
        have hpos := (btSub_spec T dm).1
        rw [Fin.sum_univ_castSucc]; dsimp only [Fin.val_last, Fin.val_castSucc]
        rw [add_comm, ← hdm,
          show btSub T dm = (btSub T dm - 1) + 1 by omega, btRUIter_add, btRUIter_add, hf]
        dsimp [btRUIter]; rw [h1]; exact ihm (by omega)
    have hsum_symm : (∑ r : Fin (T.valency d.fst - 1), btSub T ((btPrev T)^[r.1 + 1] d)) =
        btSub T d.symm - 1 := by
      have hrc := (btSub_spec T d.symm).2.2
      let rev : Fin (T.valency d.fst - 1) ≃ Fin (T.valency d.fst - 1) :=
        { toFun := fun r => ⟨T.valency d.fst - 2 - r.1, by omega⟩
          invFun := fun r => ⟨T.valency d.fst - 2 - r.1, by omega⟩
          left_inv := fun r => Fin.ext (by dsimp; omega)
          right_inv := fun r => Fin.ext (by dsimp; omega) }
      have : (∑ r : Fin (T.valency d.fst - 1), btSub T ((btPrev T)^[r.1 + 1] d)) =
          ∑ k : Fin (T.valency d.fst - 1), btSub T ((T.nextDart)^[k.1 + 1] d) := by
        rw [← Equiv.sum_comp rev]; refine Finset.sum_congr rfl fun r _ => congrArg (btSub T) ?_
        have hi : ∀ k x, (T.nextDart)^[k] ((btPrev T)^[k] x) = x := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              btNext_prev, ih]
        apply (btNextEquiv T).injective.iterate ((rev r).1 + 1)
        change (T.nextDart)^[(rev r).1 + 1] _ = (T.nextDart)^[(rev r).1 + 1] _
        rw [hi, ← Function.iterate_add_apply,
          show (rev r).1 + 1 + (r.1 + 1) = T.valency d.fst by dsimp [rev]; have := r.2; omega,
          (hval.2.2.2 d).1]
      rw [this]; exact Nat.eq_sub_of_add_eq' hrc.symm
    have hdr := hsum_symm ▸ hdrain0 (T.valency d.fst - 1) le_rfl
    have hf0 := btRightUp_fill T (btSub T d) d [] ⟨hc, fun _ _ _ hr hp _ => by simp at hp; omega⟩
      rfl le_rfl
    have htot : (btSub T d.symm - 1) + (btSub T d - 1) = h - 1 := by
      have := (btSub_spec T d).1; have := (btSub_spec T d.symm).1
      have := (btSub_spec T d).2.1; dsimp [h, e]; omega
    have hfull : btRUIter T (h - 1) (btMouth T d) =
        some (d, List.replicate (T.valency d.snd - 1) true) := by
      rw [← htot, btRUIter_add]; change (match btRUIter T _ (d, _) with
        | none => _ | some s' => _) = _
      rw [hdr]; simpa [btDarts] using hf0
    have hdn_m : btDarts T d (btMouth T d).2 (btMouth T d).2.length = T.nextDart d := by
      dsimp [btMouth]; rw [List.length_replicate, hd_rep]
      have hsf : ∀ k x, (fun y => btStep T y false)^[k] x = (btPrev T)^[k] x := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
      rw [hsf, ← btNext_prev T ((btPrev T)^[T.valency d.fst - 1] d)]
      congr 1; rw [← Function.iterate_succ_apply' (btPrev T),
        show (T.valency d.fst - 1).succ = T.valency d.fst by omega, (hval.2.2.2 d).2]
    have hrad : btRUIter T (btSub T (T.nextDart d) - 1) (btMouth T d) =
        some (btRadP T (T.nextDart d)) := by
      have hkt_m : btTailRun true (btMouth T d).2 = 0 := by
        dsimp [btMouth]; cases T.valency d.fst - 1 with
        | zero => rfl
        | succ r => rw [btTailRun, List.reverse_replicate, List.replicate_succ]; rfl
      have hf := btRightUp_fill T (btSub T (T.nextDart d)) d (btMouth T d).2 (hmouth_v d hc)
        hkt_m (by rw [hdn_m])
      rw [hdn_m] at hf; dsimp only [btMouth, btRadP] at hf ⊢
      rw [btPrev_next]; exact hf
    exact ⟨hdr, hfull, hrad⟩
  have hsome : ∀ (i : Fin e) (l : Fin h), btRUIter T l.1 (btMouth T (d0p i)) =
      some (btW T i l) := fun i l => by
    have : h - 1 = l.1 + (h - 1 - l.1) := by have := l.2; omega
    have hf := (horbit (d0p i) (hd0p_col i)).2.1
    rw [this, btRUIter_add] at hf
    dsimp only [btW, d0p] at hf ⊢
    generalize btRUIter T l.1 (btMouth T (btD0s T i)) = o at hf ⊢
    rcases o with _ | s
    · cases hf
    · rfl
  have hW_val : ∀ i l, btValid T (btW T i l) := fun i l => by
    have : ∀ k s₁ s₂, btValid T s₁ → btRUIter T k s₁ = some s₂ → btValid T s₂ := by
      intro k; induction k with
      | zero => intro _ _ h e; injection e with e; exact e ▸ h
      | succ k ih =>
        intro s₁ s₂ h e; dsimp [btRUIter] at e
        cases hr : btRightUp T s₁ with
        | none => rw [hr] at e; cases e
        | some sm => rw [hr] at e; exact ih sm s₂ (btValid_rightUp T h hr) e
    exact this l.1 _ _ (hmouth_v _ (hd0p_col i)) (hsome i l)
  have hW_ru : ∀ (i : Fin e) (l : Fin h) (hl : l.1 + 1 < h),
      btRightUp T (btW T i l) = some (btW T i ⟨l.1 + 1, hl⟩) := fun i l hl => by
    have := hsome i ⟨l.1 + 1, hl⟩
    rw [show (⟨l.1 + 1, hl⟩ : Fin h).1 = l.1 + 1 from rfl, btRUIter_add, hsome i l] at this
    dsimp only [btRUIter] at this
    cases hr : btRightUp T (btW T i l) <;> rw [hr] at this
    · cases this
    · exact this
  have hW_top : ∀ (i : Fin e) (l : Fin h), l.1 + 1 = h → btRightUp T (btW T i l) = none ∧
      btW T i l = (d0p i, List.replicate (T.valency (d0p i).snd - 1) true) :=
    fun i l hl => by
      have heq : btW T i l = (d0p i, List.replicate (T.valency (d0p i).snd - 1) true) := by
        have h1 := hsome i l; rw [show l.1 = h - 1 by omega,
          (horbit (d0p i) (hd0p_col i)).2.1] at h1
        exact (Option.some.inj h1).symm
      refine ⟨?_, heq⟩
      rw [heq]; dsimp only [btRightUp]
      have hkt : btTailRun true (List.replicate (T.valency (d0p i).snd - 1) true) =
          T.valency (d0p i).snd - 1 := by
        have : ∀ k, btLeadRun true (List.replicate k true) = k := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, btLeadRun, ih]
        simpa [btTailRun] using this _
      have hds : (btDarts T (d0p i) (List.replicate (T.valency (d0p i).snd - 1) true)
          (T.valency (d0p i).snd - 1)).snd = (d0p i).snd := by
        rw [hd_rep]
        have : ∀ k (x : T.tree.Dart), ((fun y => btStep T y true)^[k] x).snd = x.snd := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro x; rw [Function.iterate_succ_apply', btStep]; exact ih x
        exact this _ _
      simp only [hkt, List.length_replicate, hds]
      have hv1 := (hval.2.1 (d0p i).snd).2.2
      have hnt : ¬ T.valency (d0p i).snd - 1 + 1 < T.valency (d0p i).snd := by omega
      simp only [if_neg hnt, ↓reduceIte]
  have hW_bot : ∀ (i : Fin e) (l : Fin h), l.1 = 0 → btW T i l = btMouth T (d0p i) ∧
      btLeftDown T (btW T i l) = none := fun i l hl => by
    have heq : btW T i l = btMouth T (d0p i) := by
      have := hsome i l; rw [hl] at this; exact (Option.some.inj this).symm
    refine ⟨heq, ?_⟩; rw [heq]; dsimp only [btLeftDown, btMouth]
    have hkf : ∀ k, btLeadRun false (List.replicate k false) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    have := (hval.2.1 (d0p i).fst).2.2
    simp [hkf, show T.valency (d0p i).fst - 1 + 1 = T.valency (d0p i).fst by omega]
  -- Commutation `btLeftDown (btRightUp s) = btRightUp (btLeftDown s)` (8 lines.):
  have hld_ru1 : ∀ i : Fin e, (h1 : 1 < h) →
      btLeftDown T (btW T i ⟨1, h1⟩) = some (btW T (sh i) ⟨0, hh⟩) := fun i h1 => by
    rw [(hW_bot (sh i) ⟨0, hh⟩ rfl).1]
    have hru := hW_ru i ⟨0, hh⟩ h1; rw [(hW_bot i ⟨0, hh⟩ rfl).1] at hru
    set d := d0p i
    have hv0 := (hval.2.1 d.fst).2.2
    have hkf : ∀ k, btLeadRun false (List.replicate k false) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    have hkt : btTailRun true (List.replicate (T.valency d.fst - 1) false) = 0 := by
      cases T.valency d.fst - 1 with
      | zero => rfl
      | succ r => rw [btTailRun, List.reverse_replicate, List.replicate_succ]; rfl
    have hdn : btDarts T d (List.replicate (T.valency d.fst - 1) false)
        (T.valency d.fst - 1) = T.nextDart d := by
      rw [hd_rep]
      have : ∀ k x, (fun y => btStep T y false)^[k] x = (btPrev T)^[k] x := by
        intro k; induction k with | zero => intro _; rfl | succ k ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
      rw [this, ← btNext_prev T ((btPrev T)^[T.valency d.fst - 1] d)]
      congr 1; rw [← Function.iterate_succ_apply' (btPrev T),
        show (T.valency d.fst - 1).succ = T.valency d.fst by omega, (hval.2.2.2 d).2]
    have hsh_d : btStep T (T.nextDart d) true = d0p (sh i) := hd0p_step i
    dsimp only [btRightUp, btMouth] at hru; simp only [hkt, List.length_replicate, hdn] at hru
    by_cases hv1 : 1 < T.valency (T.nextDart d).snd
    · rw [if_pos (by omega)] at hru; rw [← Option.some.inj hru]
      dsimp only [btLeftDown]
      have hkf' : btLeadRun false (List.replicate (T.valency d.fst - 1) false ++
          true :: List.replicate (T.valency (btStep T (T.nextDart d) true).fst - 1) false) =
          T.valency d.fst - 1 := by
        have : ∀ k xs, btLeadRun false (List.replicate k false ++ true :: xs) = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro xs; simp [List.replicate_succ, btLeadRun, ih]
        exact this _ _
      rw [hkf', if_pos (by omega), if_neg (by simp)]; congr 1
      refine Prod.ext ?_ (by
        rw [hsh_d, List.drop_append, List.length_replicate,
          List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega), List.nil_append,
          show T.valency d.fst - 1 + 1 - (T.valency d.fst - 1) = 1 by omega,
          List.drop_succ_cons, List.drop_zero]; rfl)
      have ha0 := hd_ap2 d (List.replicate (T.valency d.fst - 1) false)
        (true :: List.replicate (T.valency (btStep T (T.nextDart d) true).fst - 1) false) 1
      dsimp only [btMouth]; rw [List.length_replicate] at ha0; rw [ha0, hdn]
      rw [show btDarts T (T.nextDart d)
        (true :: List.replicate (T.valency (btStep T (T.nextDart d) true).fst - 1) false) 1 =
        btStep T (T.nextDart d) true by simp [btDarts]]
      exact hsh_d
    · have hv1e : T.valency (T.nextDart d).snd = 1 := by
        have := (hval.2.1 (T.nextDart d).snd).2.2; omega
      rw [if_neg (by omega)] at hru
      by_cases h0z : 0 = T.valency d.fst - 1
      · rw [if_pos h0z] at hru; cases hru
      · rw [if_neg h0z] at hru; rw [← Option.some.inj hru]
        simp only [Nat.sub_zero, List.take_replicate,
          Nat.min_eq_left (by omega : T.valency d.fst - 1 - 1 ≤ T.valency d.fst - 1)]
        have hkf2 : btLeadRun false (List.replicate (T.valency d.fst - 1 - 1) false) =
            T.valency d.fst - 1 - 1 := by
          have : ∀ k, btLeadRun false (List.replicate k false) = k := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => simp [List.replicate_succ, btLeadRun, ih]
          exact this _
        dsimp only [btLeftDown]; rw [hkf2, if_neg (by omega)]
        have hdg1 : T.degree (T.nextDart d).symm.fst = 1 := by
          have := (hval.2.1 (T.nextDart d).symm.fst).1
          have := (hval.2.1 (T.nextDart d).symm.fst).2.1
          change T.vertexMult _ * T.degree _ = 1 at hv1e
          exact (mul_eq_one.mp hv1e).2
        have hnx_id : T.nextDart (T.nextDart d).symm = (T.nextDart d).symm :=
          ((hval.2.2.1 (T.nextDart d).symm 1).2).mpr (by rw [hdg1])
        have hnd : T.nextDart d = d0p (sh i) := by
          rw [← hsh_d]; simp [btStep, hnx_id]
        have hv1e' : T.valency (d0p (sh i)).snd = 1 := hnd ▸ hv1e
        simp [btStepInv, hv1e', hnd, btMouth, ← List.replicate_succ,
          show T.valency d.fst - 1 - 1 + 1 = T.valency (d0p (sh i)).fst - 1 by
            rw [← hnd]; change T.valency d.fst - 1 - 1 + 1 = T.valency d.fst - 1; omega]
  have hcomm : ∀ (s sR sL : BTStr T), btValid T s →
      btRightUp T s = some sR → btLeftDown T s = some sL →
      btLeftDown T sR = btRightUp T sL := fun s sR sL hs hR hL => by
    rcases s with ⟨d₀, bs⟩
    rcases btDarts_basic T with ⟨_, _, hd_ap1, _, _⟩
    have hkf_app : ∀ xs ys, btLeadRun false xs < xs.length →
        btLeadRun false (xs ++ ys) = btLeadRun false xs := by
      intro xs ys; induction xs with
      | nil => simp [btLeadRun]
      | cons x xs ih =>
        cases x <;> simp only [btLeadRun, beq_self_eq_true, ↓reduceIte, List.length_cons,
          List.cons_append]
        · intro h; rw [ih (Nat.lt_of_succ_lt_succ h)]
        · intro _; rfl
    have hkt_app : ∀ xs ys, btTailRun true ys < ys.length →
        btTailRun true (xs ++ ys) = btTailRun true ys := fun xs ys h => by
      simp only [btTailRun, List.reverse_append]
      have : ∀ a b, btLeadRun true a < a.length → btLeadRun true (a ++ b) = btLeadRun true a := by
        intro a b; induction a with
        | nil => simp [btLeadRun]
        | cons x a ih =>
          cases x <;> simp only [btLeadRun, List.length_cons, List.cons_append]
          · intro _; rfl
          · intro h'; simp [ih (Nat.lt_of_succ_lt_succ h')]
      exact this ys.reverse xs.reverse (by simpa [btTailRun] using h)
    have hrep_f : ∀ k, btLeadRun false (List.replicate k false) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    have hrep_t : ∀ k, btLeadRun true (List.replicate k true) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    have hinv_t : ∀ k (x : T.tree.Dart),
        btDarts T ((fun y => btStepInv T y true)^[k] x) (List.replicate k true) k = x := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply', List.replicate_succ]
                     dsimp [btDarts]; rw [(btStep_spec T _ true).2.1]; exact ih x
    set kf := btLeadRun false bs with hkf_def
    set kt := btTailRun true bs with hkt_def
    set dn := btDarts T d₀ bs bs.length
    have hkf_s := btLeadRun_spec false bs; have hkt_s := btTailRun_spec true bs
    have hkf_le : kf ≤ bs.length := hkf_s.1
    have hkt_le : kt ≤ bs.length := hkt_s.1
    dsimp only [btRightUp] at hR; dsimp only [btLeftDown] at hL
    have hkfe : btLeadRun false bs = kf := rfl
    have hkte0 : btTailRun true bs = kt := rfl
    clear_value kf kt
    have hkf_all : ∀ t (ht : t < kf), bs[t]'(Nat.lt_of_lt_of_le ht hkf_le) = false :=
      fun t ht => hkf_s.2.1 t (hkfe.symm ▸ ht)
    have hkf_nx : ∀ hlt : kf < bs.length, bs[kf]'hlt = true := fun hlt =>
      (getElem_congr_idx hkfe.symm).trans (hkf_s.2.2.1 (hkfe.symm ▸ hlt))
    have hkt_all : ∀ t (ht : t < kt),
        bs[bs.length - kt + t]'(by omega) = true := fun t ht =>
      (getElem_congr_idx (by rw [hkte0])).trans (hkt_s.2.1 t (hkte0.symm ▸ ht))
    have hkt_nx : ∀ hlt : kt < bs.length, bs[bs.length - 1 - kt]'
        (by omega) = false := fun hlt =>
      (getElem_congr_idx (by rw [hkte0])).trans (hkt_s.2.2.1 (hkte0.symm ▸ hlt))
    rw [hkte0] at hR; rw [hkfe] at hL
    have hv0 := (hval.2.1 d₀.fst).2.2; have hv1 := (hval.2.1 dn.snd).2.2
    have hR_split : (kt + 1 < T.valency dn.snd ∧
          sR = (d₀, bs ++ true :: List.replicate (T.valency (btStep T dn true).fst - 1) false)) ∨
        (¬ kt + 1 < T.valency dn.snd ∧ ¬ kt = bs.length ∧
          sR = (d₀, bs.take (bs.length - 1 - kt))) := by
      by_cases h1 : kt + 1 < T.valency dn.snd
      · rw [if_pos h1] at hR; exact Or.inl ⟨h1, (Option.some.inj hR).symm⟩
      · rw [if_neg h1] at hR
        by_cases h2 : kt = bs.length
        · rw [if_pos h2] at hR; cases hR
        · rw [if_neg h2] at hR; exact Or.inr ⟨h1, h2, (Option.some.inj hR).symm⟩
    have hL_split : (kf + 1 = T.valency d₀.fst ∧ ¬ kf = bs.length ∧
          sL = (btDarts T d₀ bs (kf + 1), bs.drop (kf + 1))) ∨
        (¬ kf + 1 = T.valency d₀.fst ∧
          sL = ((fun x => btStepInv T x true)^[T.valency (btStepInv T d₀ false).snd - 1]
                  (btStepInv T d₀ false),
                List.replicate (T.valency (btStepInv T d₀ false).snd - 1) true ++
                  false :: bs)) := by
      by_cases h1 : kf + 1 = T.valency d₀.fst
      · rw [if_pos h1] at hL
        by_cases h2 : kf = bs.length
        · rw [if_pos h2] at hL; cases hL
        · rw [if_neg h2] at hL; exact Or.inl ⟨h1, h2, (Option.some.inj hL).symm⟩
      · rw [if_neg h1] at hL; exact Or.inr ⟨h1, (Option.some.inj hL).symm⟩
    rcases hR_split with ⟨hR_add, rfl⟩ | ⟨hR_add, hR_end, rfl⟩ <;>
      rcases hL_split with ⟨hL_del, hL_end, rfl⟩ | ⟨hL_del, rfl⟩
    · -- `R = add`, `L = del` (`kf < bs.length`, `bs[kf] = true`):
      have hkfl : kf < bs.length := by omega
      have hkfR : btLeadRun false (bs ++ true :: List.replicate
          (T.valency (btStep T dn true).fst - 1) false) = kf :=
        hkfe ▸ hkf_app _ _ (hkfe.symm ▸ hkfl)
      dsimp only [btLeftDown, btRightUp]; rw [hkfR, if_pos hL_del, if_neg (by simp; omega)]
      have hdnL : btDarts T (btDarts T d₀ bs (kf + 1)) (bs.drop (kf + 1))
          (bs.drop (kf + 1)).length = dn := by
        have := hd_ap2 d₀ (bs.take (kf + 1)) (bs.drop (kf + 1)) (bs.drop (kf + 1)).length
        simp only [List.take_append_drop, List.length_take,
          Nat.min_eq_left (by omega : kf + 1 ≤ bs.length)] at this
        rw [show kf + 1 + (bs.drop (kf + 1)).length = bs.length by simp; omega] at this
        have htk : btDarts T d₀ (bs.take (kf + 1)) (kf + 1) = btDarts T d₀ bs (kf + 1) := by
          conv_rhs => rw [← List.take_append_drop (kf + 1) bs]
          exact (hd_ap1 _ _ _ _ (by simp; omega)).symm
        rw [← htk]; exact this.symm
      have hktL_le : btTailRun true (bs.drop (kf + 1)) ≤ kt := by
        by_cases hkl : btTailRun true (bs.drop (kf + 1)) ≤ kt
        · exact hkl
        · exfalso; have hkn : kt < bs.length := by
            have := (btTailRun_spec true (bs.drop (kf + 1))).1; simp at this; omega
          have htr := (btTailRun_spec true (bs.drop (kf + 1))).2.1
            (btTailRun true (bs.drop (kf + 1)) - 1 - kt) (by omega)
          rw [List.getElem_drop] at htr
          have htr' : bs[bs.length - 1 - kt]'
              (by omega) = true := (getElem_congr_idx (by
                have hdl : (bs.drop (kf + 1)).length = bs.length - (kf + 1) := List.length_drop
                have htl := (btTailRun_spec true (bs.drop (kf + 1))).1
                omega)).trans htr
          rw [hkt_nx hkn] at htr'; cases htr'
      rw [hdnL, if_pos (by omega)]; congr 1
      refine Prod.ext (hd_ap1 _ _ _ _ (by omega)) ?_
      dsimp only; rw [List.drop_append, show kf + 1 - bs.length = 0 by omega, List.drop_zero]
    · -- `R = add`, `L = add`:
      set dp := btStepInv T d₀ false; set w₁ := T.valency dp.snd
      set pfxL := List.replicate (w₁ - 1) true ++ [false]
      have hdnL : btDarts T ((fun x => btStepInv T x true)^[w₁ - 1] dp) (pfxL ++ bs)
          (pfxL ++ bs).length = dn := by
        rw [List.length_append, hd_ap2]
        have : btDarts T ((fun x => btStepInv T x true)^[w₁ - 1] dp) pfxL pfxL.length = d₀ := by
          dsimp [pfxL]; rw [List.length_append, hd_ap2, List.length_replicate, hinv_t]
          exact (btStep_spec T d₀ false).2.1
        rw [this]
      have hktL : btTailRun true (pfxL ++ bs) = kt := by
        have := hkt_app (List.replicate (w₁ - 1) true) (false :: bs) (by
          have : btTailRun true (false :: bs) = kt := by
            dsimp [btTailRun]; rw [List.reverse_cons]
            by_cases hk : kt < bs.length
            · exact (by
                have : ∀ a b, btLeadRun true a < a.length →
                    btLeadRun true (a ++ b) = btLeadRun true a := by
                  intro a b; induction a with
                  | nil => simp [btLeadRun]
                  | cons x a ih =>
                    cases x
                    · simp [btLeadRun]
                    · simp only [List.cons_append, btLeadRun, List.length_cons]
                      intro h'; rw [ih (by simp at h'; omega)]
                have h0 : btLeadRun true bs.reverse < bs.reverse.length := by
                  rw [List.length_reverse]; change btTailRun true bs < bs.length; rwa [hkte0]
                exact (this bs.reverse [false] h0).trans hkte0)
            · have hke : kt = bs.length := by omega
              have hrb : bs.reverse = List.replicate kt true := by
                have h0 := hkt_s.2.2.2; rw [hkte0] at h0
                simpa [hke] using congrArg List.reverse h0
              rw [hrb]
              have : ∀ k, btLeadRun true (List.replicate k true ++ [false]) = k := by
                intro k; induction k with
                | zero => rfl
                | succ k ih => simp [List.replicate_succ, btLeadRun, ih]
              exact this kt
          have htf : btTailRun true (false :: bs) = kt := this
          rw [htf]; simp; omega)
        have htf : btTailRun true (false :: bs) = kt := by
          dsimp [btTailRun]; rw [List.reverse_cons]
          by_cases hk : kt < bs.length
          · have hlr : ∀ a b, btLeadRun true a < a.length →
                btLeadRun true (a ++ b) = btLeadRun true a := by
              intro a b; induction a with
              | nil => simp [btLeadRun]
              | cons x a ih =>
                cases x
                · simp [btLeadRun]
                · simp only [List.cons_append, btLeadRun, List.length_cons]
                  intro h'; rw [ih (by simp at h'; omega)]
            have h0 : btLeadRun true bs.reverse < bs.reverse.length := by
              rw [List.length_reverse]; change btTailRun true bs < bs.length; rwa [hkte0]
            exact (hlr bs.reverse [false] h0).trans hkte0
          · have hke : kt = bs.length := by omega
            have h0 := hkt_s.2.2.2; rw [hkte0] at h0
            have hrb : bs.reverse = List.replicate kt true := by
              simpa [hke] using congrArg List.reverse h0
            rw [hrb]
            have : ∀ k, btLeadRun true (List.replicate k true ++ [false]) = k := by
              intro k; induction k with
              | zero => rfl
              | succ k ih => simp [List.replicate_succ, btLeadRun, ih]
            exact this kt
        simpa [pfxL, List.append_assoc, htf] using this
      have hkfR : btLeadRun false (bs ++ true :: List.replicate
          (T.valency (btStep T dn true).fst - 1) false) = kf := by
        by_cases hk : kf < bs.length
        · rw [← hkfe]; exact hkf_app _ _ (hkfe.symm ▸ hk)
        · have hke : kf = bs.length := by omega
          have hbs : bs = List.replicate kf false := by
            have h0 := hkf_s.2.2.2; rw [hkfe] at h0
            simpa [hke] using h0
          conv_lhs => rw [hbs]
          have : ∀ k xs, btLeadRun false (List.replicate k false ++ true :: xs) = k := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ih => intro xs; simp [List.replicate_succ, btLeadRun, ih]
          exact this _ _
      have hlin : List.replicate (w₁ - 1) true ++ false :: bs = pfxL ++ bs := by
        simp [pfxL, List.append_assoc]
      dsimp only [btLeftDown, btRightUp]; rw [hkfR, if_neg hL_del, hlin, hktL, hdnL,
        if_pos hR_add]; simp [pfxL, dp, w₁, List.append_assoc]
    · -- `R = del`, `L = del`: either `kf + kt = bs.length` (`s = radP`, both = `topP`) or disjoint.
      have hkn : kt < bs.length := by omega
      have hkfl : kf < bs.length := by omega
      have hsum_le : kf + kt ≤ bs.length := by
        by_contra hgt
        have u1 := hkf_all (bs.length - kt) (by omega)
        have u2 : bs[bs.length - kt]'(by omega) = true :=
          (getElem_congr_idx (by omega)).trans (hkt_all 0 (by omega))
        exact Bool.false_ne_true (u1.symm.trans u2)
      have hkte : kt + 1 = T.valency dn.snd := by
        by_cases ht1 : 1 ≤ kt
        swap
        · omega
        have hsub_add : bs.length - kt + kt = bs.length := Nat.sub_add_cancel hkt_le
        have := hs.2 (bs.length - kt) kt true ht1 (le_of_eq hsub_add) hkt_all
        have hds : (btDarts T d₀ bs (bs.length - kt)).snd = dn.snd := by
          have hst : ∀ r q (hqr : q + r ≤ bs.length),
              (∀ t (ht : t < r), bs[q + t]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht q) hqr) =
                true) →
              (btDarts T d₀ bs (q + r)).snd = (btDarts T d₀ bs q).snd := by
            intro r; induction r with
            | zero => intro _ _ _; rfl
            | succ r ih =>
              intro q hq hf; rw [show q + (r + 1) = q + r + 1 by omega,
                hd_step _ _ _ (by omega), hf r (by omega), btStep]
              exact ih q (by omega) fun t ht => hf t (by omega)
          simpa [show bs.length - kt + kt = bs.length by omega] using
            (hst kt (bs.length - kt) (by omega) hkt_all).symm
        dsimp [btRunVert] at this; rw [hds] at this; omega
      by_cases hov : kf + kt = bs.length
      · have hk1 : 1 ≤ kf := by omega
        have ht1 : 1 ≤ kt := by omega
        -- both sides equal `some (topP (next d₀))`.
        have hbs : bs = List.replicate kf false ++ List.replicate kt true := by
          have := hkt_s.2.2.2; rw [hkte0, show bs.length - kt = kf by omega] at this
          have htk : bs.take kf = List.replicate kf false :=
            List.ext_getElem (by simp; omega) fun t h1 h2 => by
              rw [List.getElem_take, List.getElem_replicate]
              exact hkf_all t (by simp at h2; omega)
          rwa [htk] at this
        set dp := T.nextDart d₀
        have hdm : btDarts T d₀ bs kf = dp := by
          have h1 : btDarts T d₀ bs kf = btDarts T d₀ (List.replicate kf false) kf := by
            conv_lhs => rw [hbs]
            exact hd_ap1 d₀ (List.replicate kf false) (List.replicate kt true) kf (by simp)
          rw [h1, hd_rep]
          have : ∀ r x, (fun y => btStep T y false)^[r] x = (btPrev T)^[r] x := by
            intro r; induction r with | zero => intro _; rfl | succ r ih =>
              intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
          rw [this, ← btNext_prev T ((btPrev T)^[kf] d₀)]; congr 1
          rw [← Function.iterate_succ_apply' (btPrev T),
            show kf.succ = T.valency d₀.fst from hL_del, (hval.2.2.2 d₀).2]
        have hdn_s : dn.snd = dp.snd := by
          have : dn = btDarts T dp (List.replicate kt true) kt := by
            have ha := hd_ap2 d₀ (List.replicate kf false) (List.replicate kt true) kt
            rw [List.length_replicate] at ha
            have h1 : btDarts T d₀ bs kf = btDarts T d₀ (List.replicate kf false) kf := by
              conv_lhs => rw [hbs]
              exact hd_ap1 d₀ (List.replicate kf false) (List.replicate kt true) kf (by simp)
            dsimp [dn]; conv_lhs => rw [hbs]
            rw [List.length_append, List.length_replicate, List.length_replicate, ha, ← h1, hdm]
          rw [this, hd_rep]
          have : ∀ r (x : T.tree.Dart), ((fun y => btStep T y true)^[r] x).snd = x.snd := by
            intro r; induction r with | zero => intro _; rfl | succ r ih =>
              intro x; rw [Function.iterate_succ_apply', btStep]; exact ih x
          exact this kt dp
        have hsR : bs.take (bs.length - 1 - kt) = List.replicate (kf - 1) false := by
          rw [show bs.length - 1 - kt = kf - 1 by omega]; conv_lhs => rw [hbs]
          rw [List.take_append_of_le_length (by rw [List.length_replicate]; omega),
            List.take_replicate]; simp
        have hsL : bs.drop (kf + 1) = List.replicate (kt - 1) true := by
          conv_lhs => rw [hbs, show kt = 1 + (kt - 1) by omega, List.replicate_add,
            ← List.append_assoc, List.drop_left' (by simp)]
        have hdL : btDarts T d₀ bs (kf + 1) = btStep T dp true := by
          rw [hd_step _ _ _ (by omega), hdm, hkf_nx hkfl]
        have hlhs : btLeftDown T (d₀, bs.take (bs.length - 1 - kt)) = some (btTopP T dp) := by
          rw [hsR]; dsimp only [btLeftDown]; rw [hrep_f, if_neg (by omega)]
          simp [btStepInv, dp, btTopP, ← List.replicate_succ,
            show kf - 1 + 1 = T.valency dp.fst - 1 by
              change kf - 1 + 1 = T.valency d₀.fst - 1; omega]
        have hrhs : btRightUp T (btDarts T d₀ bs (kf + 1), bs.drop (kf + 1)) =
            some (btTopP T dp) := by
          rw [hdL, hsL]; dsimp only [btRightUp]
          have hkt' : btTailRun true (List.replicate (kt - 1) true) = kt - 1 := by
            simpa [btTailRun] using hrep_t (kt - 1)
          have hdn' : btDarts T (btStep T dp true) (List.replicate (kt - 1) true) (kt - 1) =
              btStepInv T dp true := by
            rw [hd_rep]
            have : ∀ r (x : T.tree.Dart),
                ((fun y => btStep T y true)^[r] x).symm = (T.nextDart)^[r] x.symm := by
              intro r; induction r with | zero => intro _; rfl | succ r ih =>
                intro x; rw [Function.iterate_succ_apply']
                have hst : ∀ z : T.tree.Dart, (btStep T z true).symm = T.nextDart z.symm :=
                  fun z => by dsimp only [btStep]; exact SimpleGraph.Dart.symm_symm _
                rw [hst, ih, Function.iterate_succ_apply']
            apply SimpleGraph.Dart.symm_involutive.injective
            rw [this, show (btStep T dp true).symm = T.nextDart dp.symm by simp [btStep],
              ← Function.iterate_succ_apply, show (kt - 1).succ = T.valency dp.symm.fst - 1 by
                change kt - 1 + 1 = T.valency dp.snd - 1; rw [← hdn_s]; omega]
            dsimp [btStepInv]; rw [SimpleGraph.Dart.symm_symm]
            refine (btNextEquiv T).injective ?_
            change T.nextDart ((T.nextDart)^[T.valency dp.symm.fst - 1] dp.symm) =
              T.nextDart (btPrev T dp.symm)
            rw [btNext_prev, ← Function.iterate_succ_apply' T.nextDart,
              show (T.valency dp.symm.fst - 1).succ = T.valency dp.symm.fst by
                change T.valency dp.snd - 1 + 1 = T.valency dp.snd; rw [← hdn_s]; omega,
              (hval.2.2.2 dp.symm).1]
          have hdis : (btStepInv T dp true).snd = dp.snd := rfl
          rw [hkt', List.length_replicate, hdn', hdis, ← hdn_s, if_pos (by omega),
            (btStep_spec T dp true).2.1]
          have hd0' : btStep T dp true = (fun x => btStepInv T x true)^[kt] dp := by
            have : (fun x => btStep T x true)^[kt] (btStep T dp true) = dp := by
              rw [show kt = 1 + (kt - 1) by omega, Function.iterate_add_apply,
                Function.iterate_one, ← hd_rep, hdn', (btStep_spec T dp true).2.1]
            have hi : ∀ r x, (fun y => btStepInv T y true)^[r]
                ((fun y => btStep T y true)^[r] x) = x := by
              intro r; induction r with | zero => intro _; rfl | succ r ih =>
                intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                  (btStep_spec T _ true).1, ih]
            simpa [hi] using congrArg ((fun y => btStepInv T y true)^[kt]) this
          rw [hd0']; congr 1; simp [btTopP, ← hdn_s, ← hkte,
            show List.replicate (kt - 1) true ++ true :: List.replicate (T.valency dp.fst - 1)
              false =
              List.replicate kt true ++ List.replicate (T.valency dp.fst - 1) false by
              conv_rhs => rw [show kt = (kt - 1) + 1 by omega, List.replicate_add]
              simp [List.append_assoc]]
        exact hlhs.trans hrhs.symm
      · -- Strictly disjoint: `kf + 1 ≤ bs.length - 1 - kt`.
        have hdis : kf + 1 ≤ bs.length - 1 - kt := by
          have : kf + kt < bs.length := by omega
          by_cases he : kf = bs.length - 1 - kt
          · have u1 : bs[kf]'hkfl = true := hkf_nx hkfl
            have u2 : bs[kf]'hkfl = false :=
              (getElem_congr_idx he).trans (hkt_nx hkn)
            exact absurd (u2.symm.trans u1) Bool.false_ne_true
          · omega
        have hkfR : btLeadRun false (bs.take (bs.length - 1 - kt)) = kf := by
          have := hkf_app (bs.take (bs.length - 1 - kt)) (bs.drop (bs.length - 1 - kt))
          rw [List.take_append_drop, hkfe] at this; symm; refine this ?_
          by_contra hge
          have h1 := (btLeadRun_spec false (bs.take (bs.length - 1 - kt))).2.1 kf
            (by simp at hge; omega)
          rw [List.getElem_take, hkf_nx hkfl] at h1; cases h1
        have hktL : btTailRun true (bs.drop (kf + 1)) = kt := by
          have := hkt_app (bs.take (kf + 1)) (bs.drop (kf + 1))
          rw [List.take_append_drop, hkte0] at this; symm; refine this ?_
          by_contra hge
          have h1 := (btTailRun_spec true (bs.drop (kf + 1))).2.1
            (btTailRun true (bs.drop (kf + 1)) - 1 - kt) (by simp at hge; omega)
          rw [List.getElem_drop] at h1
          have h1' : bs[bs.length - 1 - kt]'(by omega) = true :=
            (getElem_congr_idx (by
              have hdl : (bs.drop (kf + 1)).length = bs.length - (kf + 1) := List.length_drop
              have htl := (btTailRun_spec true (bs.drop (kf + 1))).1
              omega)).trans h1
          rw [hkt_nx hkn] at h1'; cases h1'
        have hdnL : btDarts T (btDarts T d₀ bs (kf + 1)) (bs.drop (kf + 1))
            (bs.drop (kf + 1)).length = dn := by
          have := hd_ap2 d₀ (bs.take (kf + 1)) (bs.drop (kf + 1)) (bs.drop (kf + 1)).length
          simp only [List.take_append_drop, List.length_take,
            Nat.min_eq_left (by omega : kf + 1 ≤ bs.length)] at this
          have htk : btDarts T d₀ (bs.take (kf + 1)) (kf + 1) = btDarts T d₀ bs (kf + 1) := by
            conv_rhs => rw [← List.take_append_drop (kf + 1) bs]
            exact (hd_ap1 _ _ _ _ (by simp; omega)).symm
          rw [← htk, ← this]; congr 1; simp; omega
        dsimp only [btLeftDown, btRightUp]
        rw [hkfR, if_pos hL_del, if_neg (by simp; omega), hktL, hdnL, if_neg hR_add,
          if_neg (by simp; omega)]
        congr 1; refine Prod.ext ?_ ?_
        · conv_rhs => rw [← List.take_append_drop (bs.length - 1 - kt) bs]
          exact (hd_ap1 _ _ _ _ (by simp; omega)).symm
        · dsimp only; rw [List.drop_take, List.length_drop]
          exact congrArg (fun n => List.take n (bs.drop (kf + 1))) (by omega)
    · -- `R = del`, `L = add`:
      have hkn : kt < bs.length := by omega
      set dp := btStepInv T d₀ false; set w₁ := T.valency dp.snd
      set pfxL := List.replicate (w₁ - 1) true ++ [false]
      have hlin : List.replicate (w₁ - 1) true ++ false :: bs = pfxL ++ bs := by
        simp [pfxL, List.append_assoc]
      have hdnL : btDarts T ((fun x => btStepInv T x true)^[w₁ - 1] dp) (pfxL ++ bs)
          (pfxL ++ bs).length = dn := by
        rw [List.length_append, hd_ap2]
        have : btDarts T ((fun x => btStepInv T x true)^[w₁ - 1] dp) pfxL pfxL.length = d₀ := by
          dsimp [pfxL]; rw [List.length_append, hd_ap2, List.length_replicate, hinv_t]
          exact (btStep_spec T d₀ false).2.1
        rw [this]
      have hktL : btTailRun true (pfxL ++ bs) = kt := by
        rw [← hkte0]; exact hkt_app pfxL bs (hkte0.symm ▸ hkn)
      have hkfR : btLeadRun false (bs.take (bs.length - 1 - kt)) ≤ kf := by
        by_contra hgt
        have hlt : kf < bs.length - 1 - kt := by
          have := (btLeadRun_spec false (bs.take (bs.length - 1 - kt))).1; simp at this; omega
        have h1 := (btLeadRun_spec false (bs.take (bs.length - 1 - kt))).2.1 kf (by omega)
        rw [List.getElem_take, hkf_nx (by omega)] at h1; cases h1
      dsimp only [btLeftDown, btRightUp]
      have hkfR_ne : ¬ btLeadRun false (bs.take (bs.length - 1 - kt)) + 1 = T.valency d₀.fst := by
        intro heq
        have hle0 : kf + 1 ≤ T.valency d₀.fst := by
          rcases Nat.eq_zero_or_pos kf with hz | hpos
          · omega
          · have h0 := hs.2 0 kf false hpos (by rw [zero_add]; exact hkf_le)
              (fun t ht => by simpa only [zero_add] using hkf_all t ht)
            have h0' : kf < T.valency d₀.fst := by
              simpa only [btRunVert, btDarts, Bool.false_eq_true, ↓reduceIte] using h0
            have hlt0 : btLeadRun false (bs.take (bs.length - 1 - kt)) ≤ kf := hkfR
            omega
        exact hL_del (by omega)
      have hpl : 0 < (pfxL : List Bool).length := by simp [pfxL]
      have hlen_app : (pfxL ++ bs).length = (pfxL : List Bool).length + bs.length :=
        List.length_append
      have hne_kt : kt ≠ (pfxL ++ bs).length := by
        intro he; rw [hlen_app] at he; omega
      have hsub_app : (pfxL ++ bs).length - 1 - kt =
          (pfxL : List Bool).length + (bs.length - 1 - kt) := by
        rw [hlen_app]; generalize (pfxL : List Bool).length = pl at hpl ⊢; omega
      rw [if_neg hkfR_ne, hlin, hktL, hdnL, if_neg hR_add, if_neg hne_kt]
      congr 1; refine Prod.ext rfl ?_
      rw [hsub_app, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      simp [pfxL, dp, w₁, List.append_assoc]
  -- `btLeftDown (btW i l) = some (btW (sh i) (l - 1))` by induction on `l`.
  have hh_pos : 0 < h := hh
  have hW_ld : ∀ (m : ℕ) (hm : m + 1 < h) (i : Fin e),
      btLeftDown T (btW T i ⟨m + 1, hm⟩) = some (btW T (sh i) ⟨m, Nat.lt_of_succ_lt hm⟩) := by
    intro m; induction m with
    | zero => intro hm i; exact hld_ru1 i hm
    | succ m ih =>
      intro hm i
      have hm1 : m + 1 < h := Nat.lt_of_succ_lt hm
      have hm0 : m < h := Nat.lt_of_succ_lt hm1
      rw [hcomm _ _ _ (hW_val i ⟨m + 1, hm1⟩) (hW_ru i ⟨m + 1, hm1⟩ hm)
        (ih hm1 i), hW_ru (sh i) ⟨m, hm0⟩ hm1]
  have hW_ld' : ∀ (i : Fin e) (l : Fin h) (hl : 0 < l.1),
      btLeftDown T (btW T i l) =
        some (btW T (sh i) ⟨l.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩) :=
    fun i l hl => by
    have hmlt : l.1 - 1 + 1 < h := (Nat.sub_add_cancel hl).symm ▸ l.2
    simpa [show (⟨l.1 - 1 + 1, hmlt⟩ : Fin h) = l from Fin.ext (Nat.sub_add_cancel hl)] using
      hW_ld (l.1 - 1) hmlt i
  have hhm1 : h - 1 < h := Nat.sub_lt hh_pos Nat.one_pos
  have hhm1_eq : h - 1 + 1 = h := Nat.sub_add_cancel hh_pos
  have hrem : ∀ (i : Fin e) (l : Fin h) (k : ℕ),
      (btRUIter T k (btW T i l)).isSome = true ↔ l.1 + k < h := fun i l k => by
    have hl2 : l.1 < h := l.2
    refine ⟨fun hs => ?_, fun hlt => ?_⟩
    · by_contra hge
      have hk : k = (h - 1 - l.1) + 1 + (k - (h - l.1)) := by dsimp only [h] at *; omega
      have htop : btRUIter T (h - 1 - l.1) (btW T i l) =
          some (btW T i ⟨h - 1, hhm1⟩) := by
        have := hsome i ⟨h - 1, hhm1⟩
        rw [show (⟨h - 1, hhm1⟩ : Fin h).1 = l.1 + (h - 1 - l.1) by
          dsimp only [h] at *; omega, btRUIter_add, hsome i l] at this
        exact this
      rw [hk, btRUIter_add, btRUIter_add, htop] at hs
      dsimp [btRUIter] at hs; rw [(hW_top i ⟨h - 1, hhm1⟩ hhm1_eq).1] at hs
      simp at hs
    · have := hsome i ⟨l.1 + k, hlt⟩
      rw [show (⟨l.1 + k, hlt⟩ : Fin h).1 = l.1 + k from rfl, btRUIter_add, hsome i l] at this
      dsimp at this; rw [this]; rfl
  have hW_inj : ∀ u₁ u₂ : Fin e × Fin h, btW T u₁.1 u₁.2 = btW T u₂.1 u₂.2 → u₁ = u₂ :=
    fun ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq => by
      have hl : l₁ = l₂ := Fin.ext (by
        have h1 := (hrem i₁ l₁ (h - 1 - l₁.1)).mpr (by have := l₁.2; dsimp only [h] at *; omega)
        have h2 := (hrem i₂ l₂ (h - 1 - l₂.1)).mpr (by have := l₂.2; dsimp only [h] at *; omega)
        rw [heq, hrem] at h1; rw [← heq, hrem] at h2; dsimp only [h] at *; omega)
      subst hl
      have ht : btW T i₁ ⟨h - 1, hhm1⟩ = btW T i₂ ⟨h - 1, hhm1⟩ := by
        have u1 := hsome i₁ ⟨h - 1, hhm1⟩; have u2 := hsome i₂ ⟨h - 1, hhm1⟩
        rw [show (⟨h - 1, hhm1⟩ : Fin h).1 = l₁.1 + (h - 1 - l₁.1) by
          have := l₁.2; dsimp only [h] at *; omega, btRUIter_add] at u1 u2
        rw [hsome i₁ l₁, heq] at u1; rw [hsome i₂ l₁] at u2
        exact Option.some.inj (u1.symm.trans u2)
      rw [(hW_top i₁ _ hhm1_eq).2, (hW_top i₂ _ hhm1_eq).2] at ht
      exact Prod.ext ((btD0s_spec T).2.1 (Prod.mk.inj ht).1) rfl
  -- Unique `u` with `btW u = btRadP (d0s j)`, and `btW (sh u.1) u.2 = btTopP (d0s j)`.
  have hW_rad : ∀ j : Fin e, ∃! u : Fin e × Fin h, btW T u.1 u.2 = btRadP T (btD0s T j) :=
    fun j => by
      let d := btD0s T j
      have hl_lt : btSub T d - 1 < h := by
        have := (btSub_spec T d).1; have := (btSub_spec T d.symm).1
        have := (btSub_spec T d).2.1; dsimp [h, e]; omega
      let l₀ : Fin h := ⟨btSub T d - 1, hl_lt⟩
      rcases (btD0s_spec T).2.2.1 (btPrev T d) (hd0_col j) with ⟨i₀, hi₀⟩
      have heq : btW T i₀ l₀ = btRadP T d := by
        have h1 := hsome i₀ l₀
        have h2 := (horbit (d0p i₀) (hd0p_col i₀)).2.2
        have hnd0 : T.nextDart (d0p i₀) = d := by
          dsimp only [d0p]; rw [hi₀, btNext_prev]
        rw [hnd0] at h2
        exact Option.some.inj (h1.symm.trans h2)
      exact ⟨(i₀, l₀), heq, fun u hu => hW_inj u (i₀, l₀) (hu.trans heq.symm)⟩
  have hW_topP : ∀ (j : Fin e) (u : Fin e × Fin h), btW T u.1 u.2 = btRadP T (btD0s T j) →
      btW T (sh u.1) u.2 = btTopP T (btD0s T j) := fun j ⟨i, l⟩ heq => by
    let d := btD0s T j
    have hv0 := (hval.2.1 d.fst).2.2; have hv1 := (hval.2.1 d.snd).2.2
    have hrep_f : ∀ k, btLeadRun false (List.replicate k false) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    have hrep_t : ∀ k, btLeadRun true (List.replicate k true) = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, btLeadRun,
        ih]
    by_cases hl1 : l.1 + 1 < h
    · -- `btLeftDown (btRightUp (btRadP d)) = some (btTopP d)`:
      have hld := hW_ld' i ⟨l.1 + 1, hl1⟩ (Nat.succ_pos _)
      have hru := hW_ru i l hl1; rw [heq] at hru
      have hv0_gt : 1 < T.valency d.fst := by
        by_contra hle; have h1 : T.valency d.fst = 1 := by omega
        have : btRightUp T (btRadP T d) = none := by
          dsimp [btRadP, btRightUp]; simp only [h1, Nat.sub_self, List.replicate_zero,
            List.nil_append, List.length_replicate]
          have hkt : btTailRun true (List.replicate (T.valency d.snd - 1) true) =
              T.valency d.snd - 1 := by simpa [btTailRun] using hrep_t _
          have hpd : btPrev T d = d := by
            have := (hval.2.2.2 d).2; rwa [h1, Function.iterate_one] at this
          have hds : (btDarts T d (List.replicate (T.valency d.snd - 1) true)
              (T.valency d.snd - 1)).snd = d.snd := by
            rw [hd_rep]
            have : ∀ k (x : T.tree.Dart), ((fun y => btStep T y true)^[k] x).snd = x.snd := by
              intro k; induction k with | zero => intro _; rfl | succ k ih =>
                intro x; rw [Function.iterate_succ_apply', btStep]; exact ih x
            exact this _ d
          rw [hkt, hpd, hds, if_neg (by omega), if_pos rfl]
        rw [this] at hru; cases hru
      have hru_eq : btRightUp T (btRadP T d) =
          some (btPrev T d, List.replicate (T.valency d.fst - 2) false) := by
        dsimp only [btRadP, btRightUp]
        have hkt : btTailRun true (List.replicate (T.valency d.fst - 1) false ++
            List.replicate (T.valency d.snd - 1) true) = T.valency d.snd - 1 := by
          have : ∀ k, btLeadRun true (List.replicate k true ++
              List.replicate (T.valency d.fst - 1) false) = k := by
            intro k; induction k with
            | zero => obtain ⟨r, hr⟩ : ∃ r, T.valency d.fst - 1 = r + 1 :=
                ⟨T.valency d.fst - 2, by omega⟩; simp [hr, List.replicate_succ, btLeadRun]
            | succ k ih => simp [List.replicate_succ, btLeadRun, ih]
          simpa [btTailRun, List.reverse_append] using this _
        have hds : (btDarts T (btPrev T d) (List.replicate (T.valency d.fst - 1) false ++
            List.replicate (T.valency d.snd - 1) true)
            ((T.valency d.fst - 1) + (T.valency d.snd - 1))).snd = d.snd := by
          have ha := hd_ap2 (btPrev T d) (List.replicate (T.valency d.fst - 1) false)
            (List.replicate (T.valency d.snd - 1) true) (T.valency d.snd - 1)
          rw [List.length_replicate] at ha
          rw [ha, hd_rep]
          have ht : ∀ k (x : T.tree.Dart), ((fun y => btStep T y true)^[k] x).snd = x.snd := by
            intro k; induction k with | zero => intro _; rfl | succ k ih =>
              intro x; rw [Function.iterate_succ_apply', btStep]; exact ih x
          rw [ht, hd_rep]
          have hf : ∀ k x, (fun y => btStep T y false)^[k] x = (btPrev T)^[k] x := by
            intro k; induction k with | zero => intro _; rfl | succ k ih =>
              intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
          rw [hf, ← Function.iterate_succ_apply (btPrev T),
            show (T.valency d.fst - 1).succ = T.valency d.fst by omega, (hval.2.2.2 d).2]
        simp only [hkt, List.length_append, List.length_replicate, hds]
        rw [if_neg (by omega), if_neg (by omega)]; congr 1
        rw [show T.valency d.fst - 1 + (T.valency d.snd - 1) - 1 - (T.valency d.snd - 1) =
          T.valency d.fst - 2 by omega, List.take_append_of_le_length (by simp; omega),
          List.take_replicate, Nat.min_eq_left (by omega)]
      have hbeq : btW T i ⟨l.1 + 1, hl1⟩ =
          (btPrev T d, List.replicate (T.valency d.fst - 2) false) :=
        Option.some.inj (hru.symm.trans hru_eq)
      rw [hbeq] at hld
      dsimp only [btLeftDown] at hld
      rw [hrep_f, show (btPrev T d).fst = d.fst from rfl, if_neg (by omega)] at hld
      simp only [btStepInv, btNext_prev] at hld
      refine (Option.some.inj hld).symm.trans ?_
      dsimp only [btTopP, d]; refine Prod.ext rfl ?_
      rw [show false :: List.replicate (T.valency d.fst - 2) false =
          List.replicate (T.valency d.fst - 2 + 1) false from rfl,
        show T.valency d.fst - 2 + 1 = T.valency d.fst - 1 by omega]
    · -- `l = h - 1`, so `v₀ = 1`, `d = d0s i`, `btW (sh i) (h - 1) = (d0s (sh i), true^{v₁'-1}) =
      -- btTopP d`.
      have hle : l.1 + 1 = h := by have := l.2; omega
      have h1 := (hW_top i l hle).2; rw [heq] at h1
      have hv01 : T.valency d.fst = 1 := by
        by_contra hgt
        have hv0p := (hval.2.1 d.fst).2.2
        have h0 := congrArg (fun s : BTStr T => s.2[0]?) h1
        obtain ⟨r, hr⟩ : ∃ r, T.valency d.fst - 1 = r + 1 := ⟨T.valency d.fst - 2, by omega⟩
        dsimp only [btRadP, d] at h0 hr
        rw [hr, List.replicate_succ, List.cons_append, List.getElem?_cons_zero] at h0
        have hfalse : (List.replicate (T.valency (d0p i).snd - 1) true)[0]? = some false := h0.symm
        rcases Nat.eq_zero_or_pos (T.valency (d0p i).snd - 1) with hz | hpos
        · rw [hz] at hfalse; cases hfalse
        · obtain ⟨k, hk⟩ : ∃ k, T.valency (d0p i).snd - 1 = k + 1 :=
            ⟨T.valency (d0p i).snd - 2, by omega⟩
          rw [hk, List.replicate_succ] at hfalse; cases hfalse
      have hdg1 : T.degree d.fst = 1 :=
        (mul_eq_one.mp (hv01 : T.vertexMult d.fst * T.degree d.fst = 1)).2
      have hnx_d : T.nextDart d = d := ((hval.2.2.1 d 1).2).mpr (by simp [hdg1])
      have hpd : btPrev T d = d := by simpa [btPrev_next] using congrArg (btPrev T) hnx_d.symm
      have hdi : T.nextDart (d0p i) = d := by
        simpa [btNext_prev] using (congrArg T.nextDart (Prod.mk.inj h1).1).symm
      have hsh_d : d0p (sh i) = btStep T d true := (hdi ▸ hd0p_step i).symm
      rw [(hW_top (sh i) l hle).2, hsh_d]
      have hsd : (btStep T d true).snd = d.snd := rfl
      have hst_eq : btStep T d true = (fun x => btStepInv T x true)^[T.valency d.snd - 1] d := by
        have hi : ∀ r x, (fun y => btStep T y true)^[r]
            ((fun y => btStepInv T y true)^[r] x) = x := by
          intro r; induction r with | zero => intro _; rfl | succ r ih =>
            intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              (btStep_spec T _ true).2.1, ih]
        have hs : ∀ r (x : T.tree.Dart),
            ((fun y => btStep T y true)^[r] x).symm = (T.nextDart)^[r] x.symm := by
          intro r; induction r with | zero => intro _; rfl | succ r ih =>
            intro x; rw [Function.iterate_succ_apply']
            have hst : ∀ z : T.tree.Dart, (btStep T z true).symm = T.nextDart z.symm :=
              fun z => by dsimp only [btStep]; exact SimpleGraph.Dart.symm_symm _
            rw [hst, ih, Function.iterate_succ_apply']
        have hrot : (fun y => btStep T y true)^[T.valency d.snd] d = d :=
          SimpleGraph.Dart.symm_involutive.injective (by rw [hs]; exact (hval.2.2.2 d.symm).1)
        have h1' : (fun y => btStep T y true)^[T.valency d.snd - 1] (btStep T d true) = d := by
          have hv1 := (hval.2.1 d.snd).2.2
          rwa [← Function.iterate_succ_apply,
            show (T.valency d.snd - 1).succ = T.valency d.snd by omega]
        have hi2 : ∀ r x, (fun y => btStepInv T y true)^[r]
            ((fun y => btStep T y true)^[r] x) = x := by
          intro r; induction r with | zero => intro _; rfl | succ r ih =>
            intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              (btStep_spec T _ true).1, ih]
        simpa [hi2] using congrArg ((fun y => btStepInv T y true)^[T.valency d.snd - 1]) h1'
      have hsd' : ((fun x => btStepInv T x true)^[T.valency d.snd - 1] d).snd = d.snd :=
        hst_eq ▸ hsd
      simp [btTopP, hv01, hsd', hst_eq, d]
  exact ⟨hh, hW_val, hW_ru, hW_top, hW_bot, hW_ld', hW_inj, hW_rad, hW_topP⟩

end Mathoverflow345357
