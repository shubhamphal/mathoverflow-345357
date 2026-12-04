module

public import Mathoverflow345357.StableTubeClassification

/-!
# Auslander-Reiten mesh data and Ferrers-staircase approximations

Supporting module for `Mathoverflow345357` (MathOverflow 345357, asked by Mare on
November 6, 2019). Constructs the universal `MeshTubeData` splice, radical-factorization
sequences, and Ferrers-staircase minimal left approximations assembling a
`SplitStableTube` from local Auslander-Reiten mesh data.
-/

@[expose] public section

namespace Mathoverflow345357

universe u

/-! ### Universal splice & Ferrers-staircase helper for `MeshTubeData` -/

/-- Exact pushout + Gaussian cancellation of two 3-block short exact sequences:
`0 → U → R × Z × P → C₀ → 0` (with `π_Z = sgn₀ ∘ j₁`) and `0 → Z → C₀ × L' × P' → C' → 0`,
producing `0 → U → R × L' × (P × P') → C' → 0` and preserving left-approximation whenever every
morphism from `Z` to a target `Y` factors through `(j₁, jL, jP)`. -/
private lemma exactSeq_splice {A U R Z P C₀ L' P' C' : Type u} [Ring A]
    [AddCommGroup U] [Module A U] [AddCommGroup R] [Module A R]
    [AddCommGroup Z] [Module A Z] [AddCommGroup P] [Module A P]
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup L'] [Module A L']
    [AddCommGroup P'] [Module A P'] [AddCommGroup C'] [Module A C']
    (neg₀ : Bool)
    {ιR : U →ₗ[A] R} {ιZ : U →ₗ[A] Z} {ιP : U →ₗ[A] P}
    {πR : R →ₗ[A] C₀} {πP : P →ₗ[A] C₀}
    {j₁ : Z →ₗ[A] C₀} {jL : Z →ₗ[A] L'} {jP : Z →ₗ[A] P'}
    {q₁ : C₀ →ₗ[A] C'} {qL : L' →ₗ[A] C'} {qP : P' →ₗ[A] C'}
    (hsurj₁ : ∀ c : C₀, ∃ r z p, πR r + (if neg₀ then -j₁ z else j₁ z) + πP p = c)
    (hcomp₁ : ∀ u : U, πR (ιR u) + (if neg₀ then -j₁ (ιZ u) else j₁ (ιZ u)) + πP (ιP u) = 0)
    (hex₁ : ∀ r z p, πR r + (if neg₀ then -j₁ z else j₁ z) + πP p = 0 →
      ∃ u : U, ιR u = r ∧ ιZ u = z ∧ ιP u = p)
    (hsurj₂ : ∀ c' : C', ∃ w l' p', q₁ w + qL l' + qP p' = c')
    (hcomp₂ : ∀ z : Z, q₁ (j₁ z) + qL (jL z) + qP (jP z) = 0)
    (hex₂ : ∀ w l' p', q₁ w + qL l' + qP p' = 0 →
      ∃ z : Z, j₁ z = w ∧ jL z = l' ∧ jP z = p') :
    let sg : C' →ₗ[A] C' := if neg₀ then LinearMap.id else -LinearMap.id
    let πR' : R →ₗ[A] C' := sg.comp (q₁.comp πR)
    let πP' : P × P' →ₗ[A] C' :=
      (sg.comp (q₁.comp πP)).comp (LinearMap.fst A P P') + qP.comp (LinearMap.snd A P P')
    (∀ c' : C', ∃ r l' pp, πR' r + qL l' + πP' pp = c') ∧
    (∀ u : U, πR' (ιR u) + qL (jL (ιZ u)) + πP' (ιP u, jP (ιZ u)) = 0) ∧
    (∀ r l' pp, πR' r + qL l' + πP' pp = 0 →
      ∃ u : U, ιR u = r ∧ jL (ιZ u) = l' ∧ (ιP u, jP (ιZ u)) = pp) ∧
    (∀ {Y : Type u} [AddCommGroup Y] [Module A Y] (g : U →ₗ[A] Y)
        (αR : R →ₗ[A] Y) (αZ : Z →ₗ[A] Y) (αP : P →ₗ[A] Y),
        (∀ u, αR (ιR u) + αZ (ιZ u) + αP (ιP u) = g u) →
        ∀ (β₁ : C₀ →ₗ[A] Y) (βL : L' →ₗ[A] Y) (βP : P' →ₗ[A] Y),
          (∀ z, β₁ (j₁ z) + βL (jL z) + βP (jP z) = αZ z) →
          ∃ (γR : R →ₗ[A] Y) (γL : L' →ₗ[A] Y) (γP : P × P' →ₗ[A] Y),
            ∀ u, γR (ιR u) + γL (jL (ιZ u)) + γP (ιP u, jP (ιZ u)) = g u) := by
  have hj1 : ∀ u : U, j₁ (ιZ u) = if neg₀ then πR (ιR u) + πP (ιP u)
      else -(πR (ιR u) + πP (ιP u)) := fun u => by
    have h := hcomp₁ u; cases neg₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact eq_neg_of_add_eq_zero_right (by rw [← h]; abel)
    · exact (eq_of_sub_eq_zero (by rw [← h]; abel)).symm
  refine ⟨fun c' => ?_, fun u => ?_, fun r l' ⟨p, p'⟩ h0 => ?_, ?_⟩
  · rcases hsurj₂ c' with ⟨w, l', p', hw⟩
    rcases hsurj₁ (if neg₀ then w else -w) with ⟨r, z, p, hr⟩
    refine ⟨r, l' + jL z, (p, p' + jP z), ?_⟩
    have hc2 := hcomp₂ z
    have hsub : qL (jL z) + qP (jP z) = -q₁ (j₁ z) :=
      eq_neg_of_add_eq_zero_left (by rw [← hc2]; abel)
    cases neg₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      map_add] at hr ⊢
    · have hu : q₁ (πR r) + q₁ (πP p) = -q₁ w - q₁ (j₁ z) := by
        have : πR r + πP p = -w - j₁ z := eq_of_sub_eq_zero (by
          calc πR r + πP p - (-w - j₁ z) = (πR r + j₁ z + πP p) - (-w) := by abel
            _ = 0 := sub_eq_zero.mpr hr)
        simpa [map_add, map_sub, map_neg] using congrArg q₁ this
      have hn : -q₁ (πR r) - q₁ (πP p) = q₁ w + q₁ (j₁ z) := by
        have : -(q₁ (πR r) + q₁ (πP p)) = q₁ w + q₁ (j₁ z) := by rw [hu]; abel
        rw [← this]; abel
      calc -q₁ (πR r) + (qL l' + qL (jL z)) + (-q₁ (πP p) + (qP p' + qP (jP z)))
          = (-q₁ (πR r) - q₁ (πP p)) + (qL (jL z) + qP (jP z)) + qL l' + qP p' := by abel
        _ = q₁ w + qL l' + qP p' := by rw [hn, hsub]; abel
        _ = c' := hw
    · have hu : q₁ (πR r) + q₁ (πP p) = q₁ w + q₁ (j₁ z) := by
        have : πR r + πP p = w + j₁ z := eq_of_sub_eq_zero (by rw [← hr]; abel)
        simpa [map_add] using congrArg q₁ this
      calc q₁ (πR r) + (qL l' + qL (jL z)) + (q₁ (πP p) + (qP p' + qP (jP z)))
          = (q₁ (πR r) + q₁ (πP p)) + (qL (jL z) + qP (jP z)) + qL l' + qP p' := by abel
        _ = q₁ w + qL l' + qP p' := by rw [hu, hsub]; abel
        _ = c' := hw
  · have hc2 := hcomp₂ (ιZ u); rw [hj1 u] at hc2
    cases neg₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_add,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] at hc2 ⊢ <;>
      (rw [← hc2]; abel)
  · rcases hex₂ (if neg₀ then πR r + πP p else -(πR r + πP p)) l' p' (by
      cases neg₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_add,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply,
        LinearMap.fst_apply, LinearMap.snd_apply] at h0 ⊢ <;>
        (rw [← h0]; abel)) with ⟨z, hz1, hzL, hzP⟩
    rcases hex₁ r z p (by
      rw [hz1]; cases neg₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> abel)
      with ⟨u, rfl, rfl, rfl⟩
    exact ⟨u, rfl, hzL, Prod.ext rfl hzP⟩
  · intro Y _ _ g αR αZ αP hα β₁ βL βP hβ
    let sgY : C₀ →ₗ[A] Y := if neg₀ then β₁ else -β₁
    refine ⟨αR + sgY.comp πR, βL,
      (αP + sgY.comp πP).comp (LinearMap.fst A P P') + βP.comp (LinearMap.snd A P P'),
      fun u => ?_⟩
    rw [← hα u, ← hβ (ιZ u), hj1 u]
    cases neg₀ <;> simp only [sgY, Bool.false_eq_true, ↓reduceIte, map_neg, map_add,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] <;> abel

/-- Data of a split stable tube `ℤA_h / ⟨τ^e⟩` equipped with single Auslander-Reiten mesh squares
`0 → W(i, l) → [W(i, l + 1)] × [W(i + 1, l - 1)] × [P_j] → W(i + 1, l) → 0` (where each mesh
square carries at most one projective middle summand `pMid (i, l) : Option (Fin e)` and sign
`meshNeg (i, l) : Bool`). Both `CyclicNakayamaAlgebra K e (h + 1)` and `BrauerTreeAlgebra K T`
instantiate `MeshTubeData`, from which `SplitStableTube.ofMeshData` derives `radSeq`, `cartan_mesh`
(when right-almost-split holds), and all Ferrers-staircase `leftApprox` sequences uniformly. -/
structure MeshTubeData (K A : Type u) [Field K] [Ring A] [Algebra K A] (e h : ℕ) where
  he : 0 < e
  hh : 0 < h
  obj : Fin e ⊕ (Fin e × Fin h) → Type u
  instAG : ∀ x, AddCommGroup (obj x)
  instModK : ∀ x, Module K (obj x)
  instModA : ∀ x, Module A (obj x)
  instTower : ∀ x, @IsScalarTower K A (obj x) _ (instModA x).toSMul (instModK x).toSMul
  instFD : ∀ x, @FiniteDimensional K (obj x) _ (instAG x) (instModK x)
  splitLocal : ∀ x,
    let _ := instAG x; let _ := instModK x; let _ := instModA x; let _ := instTower x
    IsSplitLocalAlg K (Module.End A (obj x))
  noniso : ∀ x y,
    let _ := instAG x; let _ := instModA x; let _ := instAG y; let _ := instModA y
    Nonempty (obj x ≃ₗ[A] obj y) → x = y
  nonzeroHomToProj : ∀ u : Fin e × Fin h, ∃ i : Fin e,
    let _ := instAG (Sum.inr u); let _ := instModA (Sum.inr u)
    let _ := instAG (Sum.inl i); let _ := instModA (Sum.inl i)
    ∃ f : obj (Sum.inr u) →ₗ[A] obj (Sum.inl i), f ≠ 0
  decomp : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [FiniteDimensional K M],
    ∃ (N : ℕ) (idx : Fin N → Fin e ⊕ (Fin e × Fin h)),
      let _ := fun a => instAG (idx a); let _ := fun a => instModA (idx a)
      Nonempty (M ≃ₗ[A] ∀ a : Fin N, obj (idx a))
  faithful_iff : ∀ {N : ℕ} (idx : Fin N → Fin e ⊕ (Fin e × Fin h)),
    let _ := fun a => instAG (idx a); let _ := fun a => instModA (idx a)
    FaithfulSMul A (∀ a : Fin N, obj (idx a)) ↔ ∀ i : Fin e, ∃ a : Fin N, idx a = Sum.inl i
  cartan_det :
    (Matrix.of fun x y : Fin e ⊕ (Fin e × Fin h) =>
      let _ := instAG x; let _ := instModK x; let _ := instModA x; let _ := instTower x
      let _ := instAG y; let _ := instModK y; let _ := instModA y; let _ := instTower y
      (Module.finrank K (obj x →ₗ[A] obj y) : ℤ)).det = 1
  radProj : ∀ i : Fin e,
    ∃ u : Fin e × Fin h,
      let _ := instAG (Sum.inl i); let _ := instModA (Sum.inl i)
      let _ := instAG (Sum.inr u); let _ := instModA (Sum.inr u)
      ∃ π : obj (Sum.inl i) →ₗ[A] obj (Sum.inr u),
        Function.Surjective π ∧
        ∀ (y : Fin e ⊕ (Fin e × Fin h)),
          let _ := instAG y; let _ := instModA y
          ∀ g : obj (Sum.inl i) →ₗ[A] obj y,
            ¬ Function.Bijective g → ∃ f : obj (Sum.inr u) →ₗ[A] obj y, f.comp π = g
  fR : ∀ (i : Fin e) (l : Fin h) (l' : Fin h), l'.1 = l.1 + 1 →
    let _ := instAG (Sum.inr (i, l)); let _ := instModA (Sum.inr (i, l))
    let _ := instAG (Sum.inr (i, l')); let _ := instModA (Sum.inr (i, l'))
    obj (Sum.inr (i, l)) →ₗ[A] obj (Sum.inr (i, l'))
  fL : ∀ (i : Fin e) (l : Fin h) (hl : 0 < l.1),
    let _ := instAG (Sum.inr (i, l)); let _ := instModA (Sum.inr (i, l))
    let v : Fin e × Fin h := (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, ⟨l.1 - 1, by have := l.2; omega⟩)
    let _ := instAG (Sum.inr v); let _ := instModA (Sum.inr v)
    obj (Sum.inr (i, l)) →ₗ[A] obj (Sum.inr v)
  pMid : Fin e × Fin h → Option (Fin e)
  fP : ∀ (u : Fin e × Fin h) (j : Fin e), pMid u = some j →
    let _ := instAG (Sum.inr u); let _ := instModA (Sum.inr u)
    let _ := instAG (Sum.inl j); let _ := instModA (Sum.inl j)
    obj (Sum.inr u) →ₗ[A] obj (Sum.inl j)
  gP : ∀ (u : Fin e × Fin h) (j : Fin e), pMid u = some j →
    let v : Fin e × Fin h := (⟨(u.1.1 + 1) % e, Nat.mod_lt _ he⟩, u.2)
    let _ := instAG (Sum.inl j); let _ := instModA (Sum.inl j)
    let _ := instAG (Sum.inr v); let _ := instModA (Sum.inr v)
    obj (Sum.inl j) →ₗ[A] obj (Sum.inr v)
  meshNeg : Fin e × Fin h → Bool
  mesh_surj : ∀ (i : Fin e) (l : Fin h),
    let _ := fun x => instAG x; let _ := fun x => instModA x
    let v : Fin e × Fin h := (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)
    ∀ z : obj (Sum.inr v),
      ∃ (yR : ∀ hl : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)))
        (yL : ∀ hl : 0 < l.1, obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, by have := l.2; omega⟩)))
        (yP : ∀ (j : Fin e), pMid (i, l) = some j → obj (Sum.inl j)),
        (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR) else 0) +
        (if hL : 0 < l.1 then
          let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩ ⟨l.1 - 1, by have := l.2; omega⟩
            l (by dsimp; omega) (yL hL)
          if meshNeg (i, l) then -w else w else 0) -
        (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (yP j hp)) = z
  mesh_comp : ∀ (i : Fin e) (l : Fin h),
    let _ := fun x => instAG x; let _ := fun x => instModA x
    ∀ x : obj (Sum.inr (i, l)),
      (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (fR i l ⟨l.1 + 1,
        hR⟩ rfl x) else 0) +
      (if hL : 0 < l.1 then
        let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩ ⟨l.1 - 1, by have := l.2; omega⟩
          l (by dsimp; omega) (fL i l hL x)
        if meshNeg (i, l) then -w else w else 0) -
      (match hp : pMid (i, l) with
        | none => 0 | some j => gP (i, l) j hp (fP (i, l) j hp x)) = 0
  mesh_exact : ∀ (i : Fin e) (l : Fin h),
    let _ := fun x => instAG x; let _ := fun x => instModA x
    ∀ (yR : ∀ hl : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)))
      (yL : ∀ hl : 0 < l.1, obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
        ⟨l.1 - 1, by have := l.2; omega⟩)))
      (yP : ∀ (j : Fin e), pMid (i, l) = some j → obj (Sum.inl j)),
      (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (yR hR) else 0) +
      (if hL : 0 < l.1 then
        let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩ ⟨l.1 - 1, by have := l.2; omega⟩
          l (by dsimp; omega) (yL hL)
        if meshNeg (i, l) then -w else w else 0) -
      (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (yP j hp)) = 0 →
      ∃ x : obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, fR i l ⟨l.1 + 1, hR⟩ rfl x = yR hR) ∧
        (∀ hL : 0 < l.1, fL i l hL x = yL hL) ∧
        (∀ j (hp : pMid (i, l) = some j), fP (i, l) j hp x = yP j hp)
  mesh_left : ∀ (i : Fin e) (l : Fin h) (y : Fin e ⊕ (Fin e × Fin h)),
    let _ := fun x => instAG x; let _ := fun x => instModA x
    ∀ g : obj (Sum.inr (i, l)) →ₗ[A] obj y, ¬ Function.Bijective g →
      ∃ (αR : ∀ hl : l.1 + 1 < h, obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)) →ₗ[A] obj y)
        (αL : ∀ hl : 0 < l.1, obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, by have := l.2; omega⟩)) →ₗ[A] obj y)
        (αP : ∀ j, pMid (i, l) = some j → obj (Sum.inl j) →ₗ[A] obj y),
        ∀ x : obj (Sum.inr (i, l)),
          (if hR : l.1 + 1 < h then αR hR (fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
          (if hL : 0 < l.1 then αL hL (fL i l hL x) else 0) +
          (match hp : pMid (i, l) with | none => 0 | some j => αP j hp (fP (i, l) j hp x)) = g x
  mesh_right : ∀ (i : Fin e) (l : Fin h) (x : Fin e ⊕ (Fin e × Fin h)),
    let _ := fun z => instAG z; let _ := fun z => instModA z
    let v : Fin e × Fin h := (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩, l)
    ∀ g : obj x →ₗ[A] obj (Sum.inr v), ¬ Function.Bijective g →
      ∃ (βR : ∀ hl : l.1 + 1 < h, obj x →ₗ[A] obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)))
        (βL : ∀ hl : 0 < l.1, obj x →ₗ[A] obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩,
          ⟨l.1 - 1, by have := l.2; omega⟩)))
        (βP : ∀ j, pMid (i, l) = some j → obj x →ₗ[A] obj (Sum.inl j)),
        ∀ z : obj x,
          (if hR : l.1 + 1 < h then fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (βR hR z) else 0) +
          (if hL : 0 < l.1 then
            let w := fR ⟨(i.1 + 1) % e, Nat.mod_lt _ he⟩ ⟨l.1 - 1, by have := l.2; omega⟩
              l (by dsimp; omega) (βL hL z)
            if meshNeg (i, l) then -w else w else 0) -
          (match hp : pMid (i, l) with | none => 0 | some j => gP (i, l) j hp (βP j hp z)) = g z

/-- Given `MeshTubeData`, constructs the full `SplitStableTube` uniformly: derives `cartan_mesh`
from Auslander-Reiten left/right almost-split exactness on `Hom_A(X, -)`, `radSeq` on both
projective and non-projective vertices, and all Ferrers-staircase `leftApprox` sequences by a
three-step pushout/cancellation induction (single mesh square → `1 × B` column → `A × B` rectangle
→ `q`-step minimal staircase of `stairPts_spec`). -/
private lemma optGetEq {α : Type*} :
    ∀ (o : Option α) (hs : o.isSome = true) (a : α) (ho : o = some a)
      (fn : ∀ b, o = some b → Prop),
      fn a ho → fn (o.get hs) (Option.some_get hs).symm
  | _, _, _, rfl, _, h => h

private lemma meshCartan_sum {e h : ℕ} (rk : Fin e ⊕ (Fin e × Fin h) → ℕ)
    (pM : Option (Fin e)) (i i₀ : Fin e) (l : Fin h) (δ : ℤ)
    (hsh_im1 : ∀ j : Fin e, (j.1 + 1) % e = i₀.1 ↔ j = i)
    (midRk : ℕ)
    (hcod : (rk (Sum.inr (i₀, l)) : ℤ) - δ = (midRk : ℤ) - (rk (Sum.inr (i, l)) : ℤ))
    (hmid : (midRk : ℤ) =
      (if hR : l.1 + 1 < h then (rk (Sum.inr (i, ⟨l.1 + 1, hR⟩)) : ℤ) else 0) +
      (if _ : 0 < l.1 then
        (rk (Sum.inr (i₀, ⟨l.1 - 1, by have := l.2; omega⟩)) : ℤ) else 0) +
      (match pM with | none => 0 | some j => (rk (Sum.inl j) : ℤ))) :
    (∑ j : Fin e, (rk (Sum.inl j) : ℤ) * (if pM = some j then -1 else 0)) +
      (∑ w : Fin e × Fin h, (rk (Sum.inr w) : ℤ) *
        stableMeshMatrix e h (i₀, l) w) = δ := by
  simp only [stableMeshMatrix, Matrix.of_apply, hsh_im1, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have sp : (∑ j : Fin e, (rk (Sum.inl j) : ℤ) * (if pM = some j then -1 else 0)) =
      -(match pM with | none => 0 | some j => (rk (Sum.inl j) : ℤ)) := by
    cases pM <;> simp
  have s1 : (∑ w : Fin e × Fin h, (rk (Sum.inr w) : ℤ) * (if w = (i₀, l) then 1 else 0)) =
      (rk (Sum.inr (i₀, l)) : ℤ) := by simp
  have s2 : (∑ w : Fin e × Fin h, (rk (Sum.inr w) : ℤ) *
      (if w.1 = i ∧ w.2 = l then 1 else 0)) = (rk (Sum.inr (i, l)) : ℤ) := by
    rw [Finset.sum_eq_single (i, l)
      (fun ⟨_, _⟩ _ hn => by rw [if_neg fun ⟨h1, h2⟩ => hn (Prod.ext h1 h2), mul_zero])
      (by simp)]; simp
  have s3 : (∑ w : Fin e × Fin h, (rk (Sum.inr w) : ℤ) *
      (if w.1 = i ∧ w.2.1 = l.1 + 1 then 1 else 0)) =
      if hR : l.1 + 1 < h then (rk (Sum.inr (i, ⟨l.1 + 1, hR⟩)) : ℤ) else 0 := by
    split_ifs with hR
    · rw [Finset.sum_eq_single (i, ⟨l.1 + 1, hR⟩)
        (fun ⟨_, _⟩ _ hn => by
          rw [if_neg fun ⟨h1, h2⟩ => hn (Prod.ext h1 (Fin.ext h2)), mul_zero])
        (by simp)]; simp
    · exact Finset.sum_eq_zero fun ⟨_, b⟩ _ => by
        rw [if_neg fun ⟨_, hb⟩ => hR (hb ▸ b.2), mul_zero]
  have s4 : (∑ w : Fin e × Fin h, (rk (Sum.inr w) : ℤ) *
      (if w.1 = i₀ ∧ w.2.1 + 1 = l.1 then 1 else 0)) =
      if _ : 0 < l.1 then
        (rk (Sum.inr (i₀, ⟨l.1 - 1, by have := l.2; omega⟩)) : ℤ) else 0 := by
    split_ifs with hL
    · rw [Finset.sum_eq_single (i₀, ⟨l.1 - 1, by have := l.2; omega⟩)
        (fun ⟨_, b⟩ _ hn => by
          rw [if_neg fun ⟨h1, h2⟩ => hn (Prod.ext h1 (Fin.ext (by
            dsimp at h2 ⊢; omega))), mul_zero])
        (by simp)]; rw [if_pos ⟨rfl, by dsimp; omega⟩, mul_one]
    · exact Finset.sum_eq_zero fun ⟨_, b⟩ _ => by
        rw [if_neg fun ⟨_, hb⟩ => by omega, mul_zero]
  rw [sp]
  have h4 : (∑ x : Fin e × Fin h, (rk (Sum.inr x) : ℤ) * (if x = (i₀, l) then 1 else 0)) +
      (∑ x : Fin e × Fin h, (rk (Sum.inr x) : ℤ) *
        (if x.1 = i ∧ x.2 = l then 1 else 0)) -
      (∑ x : Fin e × Fin h, (rk (Sum.inr x) : ℤ) *
        (if x.1 = i ∧ x.2.1 = l.1 + 1 then 1 else 0)) -
      (∑ x : Fin e × Fin h, (rk (Sum.inr x) : ℤ) *
        (if x.1 = i₀ ∧ x.2.1 + 1 = l.1 then 1 else 0)) =
      (rk (Sum.inr (i₀, l)) : ℤ) + (rk (Sum.inr (i, l)) : ℤ) -
      (if hR : l.1 + 1 < h then (rk (Sum.inr (i, ⟨l.1 + 1, hR⟩)) : ℤ) else 0) -
      (if _ : 0 < l.1 then
        (rk (Sum.inr (i₀, ⟨l.1 - 1, by have := l.2; omega⟩)) : ℤ) else 0) := by
    rw [s1, s2, s3, s4]
  cases pM <;> (dsimp only at hmid ⊢; linarith [s1, s2, s3, s4, hcod, hmid])

private lemma MeshTubeData.not_bij_helpers {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h) :
    let _ := D.instAG; let _ := D.instModA
    (∀ (x y : Fin e ⊕ (Fin e × Fin h)) (f g : D.obj x →ₗ[A] D.obj y),
      ¬ Function.Bijective f → ¬ Function.Bijective g → ¬ Function.Bijective (f + g)) ∧
    (∀ (x y : Fin e ⊕ (Fin e × Fin h)) (f : D.obj x →ₗ[A] D.obj y),
      ¬ Function.Bijective f → ¬ Function.Bijective (-f)) ∧
    (∀ {x y : Fin e ⊕ (Fin e × Fin h)}, x ≠ y →
      ∀ f : D.obj x →ₗ[A] D.obj y, ¬ Function.Bijective f) ∧
    (∀ {x z y : Fin e ⊕ (Fin e × Fin h)} (f : D.obj z →ₗ[A] D.obj y)
      (g : D.obj x →ₗ[A] D.obj z),
      ¬ Function.Bijective f ∨ ¬ Function.Bijective g → ¬ Function.Bijective (f.comp g)) ∧
    (∀ (i : Fin e) (l : Fin h) (y : Fin e ⊕ (Fin e × Fin h))
      (αR : ∀ hl : l.1 + 1 < h, D.obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)) →ₗ[A] D.obj y)
      (αL : ∀ hl : 0 < l.1, D.obj (Sum.inr (⟨(i.1 + 1) % e, Nat.mod_lt _ D.he⟩,
        ⟨l.1 - 1, by have := l.2; omega⟩)) →ₗ[A] D.obj y)
      (αP : ∀ j, D.pMid (i, l) = some j → D.obj (Sum.inl j) →ₗ[A] D.obj y)
      (g : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y),
      (∀ x, (if hR : l.1 + 1 < h then αR hR (D.fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
        (if hL : 0 < l.1 then αL hL (D.fL i l hL x) else 0) +
        (match hp : D.pMid (i, l) with
          | none => 0 | some j => αP j hp (D.fP (i, l) j hp x)) = g x) →
      ¬ Function.Bijective g) := by
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  -- Non-bijectivity of any map factoring through `ι_(i, l)` (by locality of `End_A(W(i, l))`).
  have hnot_bij_of_diff : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (f g : D.obj x →ₗ[A] D.obj y),
      ¬ Function.Bijective f → ¬ Function.Bijective g → ¬ Function.Bijective (f + g) := by
    intro x y f g hf hg hfg
    have hxy : x = y := D.noniso x y ⟨LinearEquiv.ofBijective (f + g) hfg⟩
    subst hxy
    have _ : IsLocalRing (Module.End A (D.obj x)) := isSplitLocalAlg_isLocalRing (D.splitLocal x)
    have hbij_unit : ∀ φ : Module.End A (D.obj x), Function.Bijective φ ↔ IsUnit φ :=
      fun φ => ⟨isUnit_of_bijective_end, fun ⟨u, hu⟩ => hu ▸
        ⟨fun a b h => by
          have := congrArg u.inv h
          change (u.inv * u.val) a = (u.inv * u.val) b at this
          rwa [u.inv_val, Module.End.one_apply, Module.End.one_apply] at this,
         fun a => ⟨u.inv a, by
          change (u.val * u.inv) a = a; rw [u.val_inv, Module.End.one_apply]⟩⟩⟩
    have hu : IsUnit (f + g : Module.End A (D.obj x)) := (hbij_unit _).mp hfg
    rcases hu with ⟨u, hu⟩
    have h1 : u.inv * f + u.inv * g = 1 := by
      rw [← mul_add, ← hu, u.inv_val]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with huf | hug
    · exact hf ((hbij_unit f).mpr (by
        have : IsUnit (u.val * (u.inv * f)) := u.isUnit.mul huf
        rwa [← mul_assoc, u.val_inv, one_mul] at this))
    · exact hg ((hbij_unit g).mpr (by
        have : IsUnit (u.val * (u.inv * g)) := u.isUnit.mul hug
        rwa [← mul_assoc, u.val_inv, one_mul] at this))
  have hnot_bij_neg : ∀ (x y : Fin e ⊕ (Fin e × Fin h)) (f : D.obj x →ₗ[A] D.obj y),
      ¬ Function.Bijective f → ¬ Function.Bijective (-f) := fun x y f hf hnf =>
    hf ⟨fun a b h => hnf.1 (by change -f a = -f b; rw [h]),
      fun b => let ⟨a, ha⟩ := hnf.2 (-b); ⟨a, neg_injective ha⟩⟩
  have hnot_bij_ne : ∀ {x y : Fin e ⊕ (Fin e × Fin h)}, x ≠ y →
      ∀ f : D.obj x →ₗ[A] D.obj y, ¬ Function.Bijective f := fun hne f hf =>
    hne (D.noniso _ _ ⟨LinearEquiv.ofBijective f hf⟩)
  have hnot_bij_comp_mid : ∀ {x z y : Fin e ⊕ (Fin e × Fin h)}
      (f : D.obj z →ₗ[A] D.obj y) (g : D.obj x →ₗ[A] D.obj z),
      (¬ Function.Bijective f ∨ ¬ Function.Bijective g) →
      ¬ Function.Bijective (f.comp g) := by
    intro x z y f g h hfg
    by_cases hxy : x = y
    · subst hxy
      have hinj_g : Function.Injective g := fun a b hab => hfg.1 (by simp [hab])
      have hsurj_f : Function.Surjective f := fun b =>
        let ⟨a, ha⟩ := hfg.2 b; ⟨g a, ha⟩
      let uE : D.obj x ≃ₗ[A] D.obj x := LinearEquiv.ofBijective (f.comp g) hfg
      let pE : Module.End A (D.obj z) := g.comp (uE.symm.toLinearMap.comp f)
      let _ := isSplitLocalAlg_isLocalRing (D.splitLocal z)
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show pE + (1 - pE) = 1 by abel) with
        ⟨v, hv⟩ | ⟨v, hv⟩
      · have hinj_f : Function.Injective f := fun a b hab => by
          have h1 := congrArg (fun w => v.inv (g (uE.symm w))) hab
          change (v.inv * pE) a = (v.inv * pE) b at h1; rwa [← hv, v.inv_val] at h1
        have hbf : Function.Bijective f := ⟨hinj_f, hsurj_f⟩
        have hbg : Function.Bijective g := ⟨hinj_g, fun b =>
          let ⟨a, ha⟩ := hfg.2 (f b); ⟨a, hinj_f (ha.trans rfl)⟩⟩
        exact h.elim (fun hn => hn hbf) (fun hn => hn hbg)
      · have hg0 : ∀ a, g a = 0 := fun a => by
          have h0 : (1 - pE) (g a) = 0 := by
            change g a - g (uE.symm (uE a)) = 0; rw [uE.symm_apply_apply, sub_self]
          have h1 := congrArg v.inv h0
          change (v.inv * (1 - pE)) (g a) = v.inv 0 at h1
          rwa [← hv, v.inv_val, map_zero] at h1
        have _ := (D.splitLocal x).1
        exact one_ne_zero (α := Module.End A (D.obj x))
          (LinearMap.ext fun a => hinj_g ((hg0 a).trans (hg0 0).symm))
    · exact hnot_bij_ne hxy _ hfg
  have hmesh_not_split : ∀ (i : Fin e) (l : Fin h) (y : Fin e ⊕ (Fin e × Fin h))
      (αR : ∀ hl : l.1 + 1 < h, D.obj (Sum.inr (i, ⟨l.1 + 1, hl⟩)) →ₗ[A] D.obj y)
      (αL : ∀ hl : 0 < l.1, D.obj (Sum.inr (sh i 1,
        ⟨l.1 - 1, by have := l.2; omega⟩)) →ₗ[A] D.obj y)
      (αP : ∀ j, D.pMid (i, l) = some j → D.obj (Sum.inl j) →ₗ[A] D.obj y)
      (g : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y),
      (∀ x, (if hR : l.1 + 1 < h then αR hR (D.fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
        (if hL : 0 < l.1 then αL hL (D.fL i l hL x) else 0) +
        (match hp : D.pMid (i, l) with
          | none => 0 | some j => αP j hp (D.fP (i, l) j hp x)) = g x) →
      ¬ Function.Bijective g := by
    intro i l y αR αL αP g hfac
    let tR : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y :=
      if hR : l.1 + 1 < h then (αR hR).comp (D.fR i l ⟨l.1 + 1, hR⟩ rfl) else 0
    let tL : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y :=
      if hL : 0 < l.1 then (αL hL).comp (D.fL i l hL) else 0
    let tP : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y :=
      match hp : D.pMid (i, l) with
      | none => 0 | some j => (αP j hp).comp (D.fP (i, l) j hp)
    have h0nb : ¬ Function.Bijective (0 : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y) := fun hb => by
      have hxy := D.noniso _ _ ⟨LinearEquiv.ofBijective 0 hb⟩
      subst hxy
      have _ : Nontrivial (Module.End A (D.obj (Sum.inr (i, l)))) := (D.splitLocal _).1
      exact (one_ne_zero : (1 : Module.End A (D.obj (Sum.inr (i, l)))) ≠ 0)
        (LinearMap.ext fun z => by rcases hb.2 z with ⟨w, rfl⟩; rfl)
    have hRnb : ¬ Function.Bijective tR := by
      dsimp only [tR]; split_ifs with hR
      · exact hnot_bij_comp_mid _ _ (Or.inr (hnot_bij_ne
          (fun he => by
            have h1 := congrArg (fun z : Fin e × Fin h => z.2.1) (Sum.inr.inj he)
            dsimp at h1; omega)
          _))
      · exact h0nb
    have hLnb : ¬ Function.Bijective tL := by
      dsimp only [tL]; split_ifs with hL
      · exact hnot_bij_comp_mid _ _ (Or.inr (hnot_bij_ne
          (fun he => by
            have h1 := congrArg (fun z : Fin e × Fin h => z.2.1) (Sum.inr.inj he)
            dsimp at h1; omega)
          _))
      · exact h0nb
    let tP' : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y :=
      if hp : (D.pMid (i, l)).isSome then
        let j := (D.pMid (i, l)).get hp
        (αP j (Option.some_get hp).symm).comp (D.fP (i, l) j (Option.some_get hp).symm)
      else 0
    have hPnb : ¬ Function.Bijective tP' := by
      dsimp only [tP']; split_ifs with hp
      · exact hnot_bij_comp_mid _ _ (Or.inr (hnot_bij_ne (by simp) _))
      · exact h0nb
    have hgeq : g = tR + tL + tP' := LinearMap.ext fun x => by
      rw [← hfac x]; simp only [LinearMap.add_apply, tR, tL, tP']
      congr 1
      · congr 1 <;> (split_ifs <;> rfl)
      · by_cases hs : (D.pMid (i, l)).isSome
        · rcases Option.isSome_iff_exists.mp hs with ⟨j, ho⟩
          split
          · next hp_ => cases ho.symm.trans hp_
          · next _ hp_ =>
            cases Option.some.inj (ho.symm.trans hp_)
            rw [dif_pos hs]
            exact optGetEq (D.pMid (i, l)) hs j ho
              (fun k hk => αP j ho (D.fP (i, l) j ho x) = αP k hk (D.fP (i, l) k hk x)) rfl
        · have ho : D.pMid (i, l) = none := Option.not_isSome_iff_eq_none.mp hs
          split
          · rw [dif_neg hs, LinearMap.zero_apply]
          · next _ hp_ => cases ho.symm.trans hp_
    rw [hgeq]
    exact hnot_bij_of_diff _ _ _ _ (hnot_bij_of_diff _ _ _ _ hRnb hLnb) hPnb
  exact ⟨hnot_bij_of_diff, hnot_bij_neg, fun h => hnot_bij_ne h,
    fun f g h => hnot_bij_comp_mid f g h, hmesh_not_split⟩

lemma MeshTubeData.meshCartan {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := D.instAG; let _ := D.instModA
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j hp, D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModK; let _ := D.instModA; let _ := D.instTower
    ∃ projCol : Fin e → Fin e × Fin h → ℤ,
      ∀ (x : Fin e ⊕ (Fin e × Fin h)) (v : Fin e × Fin h),
        let cfn : (Fin e ⊕ (Fin e × Fin h)) → ℤ := fun y =>
          (Module.finrank K (D.obj x →ₗ[A] D.obj y) : ℤ)
        (∑ j : Fin e, cfn (Sum.inl j) * projCol j v) +
        (∑ w : Fin e × Fin h, cfn (Sum.inr w) * stableMeshMatrix e h v w) =
        if x = Sum.inr v then 1 else 0 := by
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, hnot_bij_comp_mid, hmesh_not_split⟩
  -- Helper packaging an optional `R`, optional `L`, and finite list of projectives `ps` into `Fin
  -- m`.
  let packMid : Option (Fin e × Fin h) → Option (Fin e × Fin h) → List (Fin e) →
      Σ m : ℕ, (Fin m → Fin e ⊕ (Fin e × Fin h)) := fun oR oL ps =>
    let L : List (Fin e ⊕ (Fin e × Fin h)) :=
      (oR.toList.map Sum.inr) ++ (oL.toList.map Sum.inr) ++ (ps.map Sum.inl)
    ⟨L.length, fun a => L.get a⟩
  -- Build single mesh object `M_(i, l)` as `(Option R) × (Option L) × (Option P)`.
  let oMod : Option (Fin e ⊕ (Fin e × Fin h)) → Type u
    | none => PUnit.{u + 1}
    | some x => D.obj x
  let oAG : ∀ o, AddCommGroup (oMod o)
    | none => PUnit.addCommGroup
    | some x => D.instAG x
  let oMK : ∀ o, Module K (oMod o)
    | none => PUnit.module
    | some x => D.instModK x
  let oMA : ∀ o, Module A (oMod o)
    | none => PUnit.module
    | some x => D.instModA x
  let oTw : ∀ o, @IsScalarTower K A (oMod o) _ (oMA o).toSMul (oMK o).toSMul
    | none => ⟨fun _ _ _ => rfl⟩
    | some x => D.instTower x
  let _ := oAG; let _ := oMK; let _ := oMA; let _ := oTw
  have oHomRank : ∀ (x : Fin e ⊕ (Fin e × Fin h)) (o : Option (Fin e ⊕ (Fin e × Fin h))),
      (Module.finrank K (D.obj x →ₗ[A] oMod o) : ℤ) =
        match o with | none => 0 | some y => (Module.finrank K (D.obj x →ₗ[A] D.obj y) : ℤ) := by
    intro x o; cases o with
    | none =>
      have _ : Subsingleton (D.obj x →ₗ[A] oMod none) :=
        ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
      simp [Module.finrank_zero_of_subsingleton]
    | some y => rfl
  -- 1. `cartan_mesh` from `Hom_A(obj x, -)` applied to the mesh sequence at `(im1, l)`.
  let im1 : Fin e → Fin e := fun i => ⟨(i.1 + e - 1) % e, Nat.mod_lt _ D.he⟩
  have him1_sh : ∀ i : Fin e, sh (im1 i) 1 = i := fun i => Fin.ext (by
    dsimp only [sh, im1]
    rw [Nat.mod_add_mod, show i.1 + e - 1 + 1 = i.1 + e by have := D.he; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  have hsh_im1 : ∀ j i : Fin e, (j.1 + 1) % e = i.1 ↔ j = im1 i := fun j i => by
    refine ⟨fun hj => Fin.ext ?_, fun h => h ▸ congrArg Fin.val (him1_sh i)⟩
    have h1 := congrArg (fun z => (z + (e - 1)) % e) hj
    dsimp only [im1] at h1 ⊢; have := D.he
    rw [show i.1 + e - 1 = i.1 + (e - 1) by omega, ← h1, Nat.mod_add_mod,
      show j.1 + 1 + (e - 1) = j.1 + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hcartan_mesh : ∃ projCol : Fin e → Fin e × Fin h → ℤ,
      ∀ (x : Fin e ⊕ (Fin e × Fin h)) (v : Fin e × Fin h),
        let cfn : (Fin e ⊕ (Fin e × Fin h)) → ℤ := fun y =>
          (Module.finrank K (D.obj x →ₗ[A] D.obj y) : ℤ)
        (∑ j : Fin e, cfn (Sum.inl j) * projCol j v) +
        (∑ w : Fin e × Fin h, cfn (Sum.inr w) * stableMeshMatrix e h v w) =
        if x = Sum.inr v then 1 else 0 := by
    refine ⟨fun j v => if D.pMid (im1 v.1, v.2) = some j then -1 else 0, fun x ⟨i₀, l⟩ => ?_⟩
    let i := im1 i₀
    have hv_eq : (sh i 1, l) = (i₀, l) := Prod.ext (him1_sh i₀) rfl
    let _ := D.instAG; let _ := D.instModK; let _ := D.instModA; let _ := D.instTower
    let _ := D.instTower; let _ := D.instFD
    let TR := ∀ hR : PLift (l.1 + 1 < h), D.obj (Sum.inr (i, ⟨l.1 + 1, hR.1⟩))
    let TL := ∀ _ : PLift (0 < l.1), D.obj (Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
    let TP := ∀ j : Fin e, ∀ _ : PLift (D.pMid (i, l) = some j), D.obj (Sum.inl j)
    let Mid := TR × TL × TP
    let ιM : D.obj (Sum.inr (i, l)) →ₗ[A] Mid :=
      LinearMap.mk ⟨fun a => (fun hR => D.fR i l ⟨l.1 + 1, hR.1⟩ rfl a, fun hL => D.fL i l hL.1 a,
          fun j hp => D.fP (i, l) j hp.1 a),
        fun a b => Prod.ext (funext fun _ => map_add _ a b) (Prod.ext
          (funext fun _ => map_add _ a b) (funext fun _ => funext fun _ => map_add _ a b))⟩
        fun r a => Prod.ext (funext fun _ => map_smul _ r a) (Prod.ext
          (funext fun _ => map_smul _ r a) (funext fun _ => funext fun _ => map_smul _ r a))
    let πR : TR →ₗ[A] D.obj (Sum.inr (sh i 1, l)) :=
      if hR : l.1 + 1 < h then (D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _)).comp
        (LinearMap.proj (PLift.up hR))
      else 0
    let πL : TL →ₗ[A] D.obj (Sum.inr (sh i 1, l)) :=
      if hL : 0 < l.1 then (sgn (D.meshNeg (i, l))).comp
        ((D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)).comp
          (LinearMap.proj (PLift.up hL))) else 0
    let πP : TP →ₗ[A] D.obj (Sum.inr (sh i 1, l)) :=
      if hp : (D.pMid (i, l)).isSome then
        let j := (D.pMid (i, l)).get hp
        have hj : D.pMid (i, l) = some j := (Option.some_get hp).symm
        (D.gP (i, l) j hj).comp
          ({ toFun := fun f => f j ⟨hj⟩, map_add' := fun _ _ => rfl,
             map_smul' := fun _ _ => rfl } : TP →ₗ[A] D.obj (Sum.inl j))
      else 0
    let πM : Mid →ₗ[A] D.obj (Sum.inr (sh i 1, l)) :=
      (πR.comp (LinearMap.fst A _ _)) +
      (πL.comp ((LinearMap.fst A _ _).comp (LinearMap.snd A _ _))) -
      (πP.comp ((LinearMap.snd A _ _).comp (LinearMap.snd A _ _)))
    have hπM_app : ∀ m : Mid, πM m =
        (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (m.1 ⟨hR⟩) else 0) +
        (if hL : 0 < l.1 then
          let w := D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) (m.2.1 ⟨hL⟩)
          if D.meshNeg (i, l) then -w else w else 0) -
        (match hp : D.pMid (i, l) with | none => 0 | some j => D.gP (i, l) j hp (m.2.2 j ⟨hp⟩)) :=
      fun m => by
        change πR m.1 + πL m.2.1 - πP m.2.2 = _
        congr 1
        · congr 1
          · dsimp only [πR]; split_ifs <;> rfl
          · dsimp only [πL, sgn]; by_cases hL : 0 < l.1
            · rw [dif_pos hL, dif_pos hL]; cases D.meshNeg (i, l) <;> rfl
            · rw [dif_neg hL, dif_neg hL]; rfl
        · dsimp only [πP]
          by_cases hs : (D.pMid (i, l)).isSome
          · rcases Option.isSome_iff_exists.mp hs with ⟨j, ho⟩
            rw [dif_pos hs]
            have hom : (match hp : D.pMid (i, l) with
                | none => 0 | some k => D.gP (i, l) k hp (m.2.2 k ⟨hp⟩)) =
                D.gP (i, l) j ho (m.2.2 j ⟨ho⟩) :=
              (by
              split
              · next hp_ => cases (ho).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((ho).symm.trans hp_); rfl)
            rw [hom]
            exact (optGetEq (D.pMid (i, l)) hs j ho
              (fun k hk => D.gP (i, l) j ho (m.2.2 j ⟨ho⟩) =
                D.gP (i, l) k hk (m.2.2 k ⟨hk⟩)) rfl).symm
          · have ho : D.pMid (i, l) = none := Option.not_isSome_iff_eq_none.mp hs
            rw [dif_neg hs]
            have hom : (match hp : D.pMid (i, l) with
                | none => 0 | some k => D.gP (i, l) k hp (m.2.2 k ⟨hp⟩)) = 0 :=
              (by
              split
              · rfl
              · next _ hp_ => cases (ho).symm.trans hp_)
            rw [hom, LinearMap.zero_apply]
    have hfd_hom : ∀ (N : Type u) [AddCommGroup N] [Module K N] [Module A N]
        [IsScalarTower K A N] [FiniteDimensional K N],
        FiniteDimensional K (D.obj x →ₗ[A] N) := fun N _ _ _ _ _ =>
      FiniteDimensional.of_injective
        (LinearMap.mk ⟨fun f => f.restrictScalars K, fun _ _ => rfl⟩ fun _ _ => rfl :
          (D.obj x →ₗ[A] N) →ₗ[K] (D.obj x →ₗ[K] N))
        fun _ _ h => LinearMap.ext fun z => LinearMap.congr_fun h z
    let _ := hfd_hom (D.obj (Sum.inr (i, l)))
    let _ := hfd_hom Mid; let _ := hfd_hom (D.obj (Sum.inr (sh i 1, l)))
    let ιpost : (D.obj x →ₗ[A] D.obj (Sum.inr (i, l))) →ₗ[K] (D.obj x →ₗ[A] Mid) :=
      LinearMap.mk ⟨fun f => ιM.comp f, fun _ _ => LinearMap.comp_add _ _ _⟩ fun c f =>
        LinearMap.ext fun z => by
          change ιM (c • f z) = c • ιM (f z)
          rw [← algebraMap_smul A c (f z), map_smul, algebraMap_smul]
    let πpost : (D.obj x →ₗ[A] Mid) →ₗ[K] (D.obj x →ₗ[A] D.obj (Sum.inr (sh i 1, l))) :=
      LinearMap.mk ⟨fun f => πM.comp f, fun _ _ => LinearMap.comp_add _ _ _⟩ fun c f =>
        LinearMap.ext fun z => by
          change πM (c • f z) = c • πM (f z)
          rw [← algebraMap_smul A c (f z), map_smul, algebraMap_smul]
    have hιM_inj : Function.Injective ιM := fun a b hab => by
      have h0 : ιM (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact sub_eq_zero.mp (hinj i l (a - b)
        (fun hR => congrFun (congrArg Prod.fst h0) ⟨hR⟩)
        (fun hL => congrFun (congrArg (fun p : Mid => p.2.1) h0) ⟨hL⟩)
        (fun j hp => congrFun (congrFun (congrArg (fun p : Mid => p.2.2) h0) j) ⟨hp⟩))
    have hπM_exact : ∀ m : Mid, πM m = 0 ↔ ∃ a, ιM a = m := fun m =>
      ⟨fun hm => by
        rcases D.mesh_exact i l (fun hR => m.1 ⟨hR⟩)
          (fun hL => m.2.1 ⟨hL⟩) (fun j hp => m.2.2 j ⟨hp⟩)
          ((hπM_app m).symm.trans hm) with ⟨a, h1, h2, h3⟩
        exact ⟨a, Prod.ext (funext fun ⟨hR⟩ => h1 hR) (Prod.ext (funext fun ⟨hL⟩ => h2 hL)
          (funext fun j => funext fun ⟨hp⟩ => h3 j hp))⟩,
       fun ⟨a, ha⟩ => ha ▸ (hπM_app (ιM a)).trans (D.mesh_comp i l a)⟩
    have hrk_ker : Module.finrank K (LinearMap.ker πpost) =
        Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, l))) := by
      have hke : LinearMap.ker πpost = LinearMap.range ιpost := by
        ext f; refine ⟨fun hf => ?_, fun ⟨g, hg⟩ =>
          hg ▸ LinearMap.ext fun z => (hπM_exact (ιM (g z))).mpr ⟨g z, rfl⟩⟩
        have hex : ∀ z, ∃ a, ιM a = f z := fun z =>
          (hπM_exact (f z)).mp (LinearMap.congr_fun hf z)
        refine ⟨LinearMap.mk ⟨fun z => (hex z).choose, fun u v => hιM_inj (by
            rw [map_add ιM, (hex (u + v)).choose_spec, (hex u).choose_spec,
              (hex v).choose_spec, map_add f])⟩ (fun r u => hιM_inj (by
            rw [map_smul ιM, (hex (r • u)).choose_spec, (hex u).choose_spec, map_smul f]; rfl)),
          LinearMap.ext fun z => (hex z).choose_spec⟩
      rw [hke]; exact LinearMap.finrank_range_of_inj fun f g h =>
        LinearMap.ext fun z => hιM_inj (LinearMap.congr_fun h z)
    have hrange_π : ∀ g : D.obj x →ₗ[A] D.obj (Sum.inr (sh i 1, l)),
        ¬ Function.Bijective g → g ∈ LinearMap.range πpost := fun g hng => by
      rcases D.mesh_right i l x g hng with ⟨βR, βL, βP, hβ⟩
      exact ⟨LinearMap.mk ⟨fun z => (fun hR => βR hR.1 z,
            fun hL => βL hL.1 z, fun j hp => βP j hp.1 z),
          fun a b => Prod.ext (funext fun _ => map_add _ a b) (Prod.ext
            (funext fun _ => map_add _ a b) (funext fun _ => funext fun _ => map_add _ a b))⟩
          (fun r a => Prod.ext (funext fun _ => map_smul _ r a) (Prod.ext
            (funext fun _ => map_smul _ r a) (funext fun _ => funext fun _ => map_smul _ r a))),
        LinearMap.ext fun z => (hπM_app _).trans (hβ z)⟩
    have hcodim : (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (sh i 1, l))) : ℤ) -
        (Module.finrank K (LinearMap.range πpost) : ℤ) =
        if x = Sum.inr (i₀, l) then 1 else 0 := by
      rw [← hv_eq]
      by_cases hx : x = Sum.inr (sh i 1, l)
      · subst hx; rw [if_pos rfl]
        have hnot_id : LinearMap.id ∉ LinearMap.range πpost := by
          rintro ⟨s, hs⟩
          have hexR : ∀ m : Mid, ∃ u, ιM u = m - s (πM m) := fun m => (hπM_exact _).mp (by
            have hs' : πM.comp s = LinearMap.id := hs
            rw [map_sub, show πM (s (πM m)) = (πM.comp s) (πM m) from rfl, hs']; exact sub_self _)
          let rM : Mid →ₗ[A] D.obj (Sum.inr (i, l)) :=
            LinearMap.mk ⟨fun m => (hexR m).choose, fun a b => hιM_inj (by
              rw [(hexR (a + b)).choose_spec, map_add (ιM), (hexR a).choose_spec,
                (hexR b).choose_spec, map_add πM, map_add s]; abel)⟩ fun c a => hιM_inj (by
              rw [(hexR (c • a)).choose_spec, map_smul ιM, (hexR a).choose_spec,
                map_smul πM, map_smul s, smul_sub]; rfl)
          have hrι : ∀ a, rM (ιM a) = a := fun a => hιM_inj (by
            change ιM (hexR (ιM a)).choose = ιM a
            rw [(hexR (ιM a)).choose_spec, (hπM_exact _).mpr ⟨a, rfl⟩, map_zero, sub_zero])
          exact hmesh_not_split i l (Sum.inr (i, l))
            (fun hR => rM.comp ({
              toFun := fun y => (fun _ => y, (0 : TL), (0 : TP))
              map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun _ => (add_zero 0).symm)
                (funext fun _ => funext fun _ => (add_zero 0).symm))
              map_smul' := fun c _ => Prod.ext rfl (Prod.ext (funext fun _ => (smul_zero c).symm)
                (funext fun _ => funext fun _ => (smul_zero c).symm)) } : _ →ₗ[A] Mid))
            (fun hL => rM.comp ({
              toFun := fun y => ((0 : TR), fun _ => y, (0 : TP))
              map_add' := fun _ _ => Prod.ext (funext fun _ => (add_zero 0).symm)
                (Prod.ext rfl (funext fun _ => funext fun _ => (add_zero 0).symm))
              map_smul' := fun c _ => Prod.ext (funext fun _ => (smul_zero c).symm)
                (Prod.ext rfl (funext fun _ => funext fun _ => (smul_zero c).symm)) } :
              _ →ₗ[A] Mid))
            (fun j hp => rM.comp ({
              toFun := fun y => ((0 : TR), (0 : TL),
                fun j' (hp' : PLift (D.pMid (i, l) = some j')) =>
                (Option.some.inj (hp.symm.trans hp'.1) ▸ y : D.obj (Sum.inl j')))
              map_add' := fun _ _ => Prod.ext (funext fun _ => (add_zero 0).symm)
                (Prod.ext (funext fun _ => (add_zero 0).symm)
                  (funext fun _ => funext fun hp' => by
                    cases Option.some.inj (hp.symm.trans hp'.1); rfl))
              map_smul' := fun c y => Prod.ext (funext fun _ => (smul_zero c).symm)
                (Prod.ext (funext fun _ => (smul_zero c).symm)
                  (funext fun _ => funext fun hp' => by
                    change Option.some.inj (hp.symm.trans hp'.1) ▸ (c • y) =
                      c • (Option.some.inj (hp.symm.trans hp'.1) ▸ y)
                    cases Option.some.inj (hp.symm.trans hp'.1); rfl)) } :
              D.obj (Sum.inl j) →ₗ[A] Mid))
            LinearMap.id (fun a => by
              have hsp : ((ιM a).1, (0 : TL), (0 : TP)) + ((0 : TR), (ιM a).2.1, (0 : TP)) +
                  ((0 : TR), (0 : TL), (ιM a).2.2) = ιM a := by simp
              conv_rhs => rw [LinearMap.id_apply, ← hrι a, ← hsp, map_add, map_add]
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
              · by_cases hR : l.1 + 1 < h
                · rw [dif_pos hR]
                  exact congrArg rM (Prod.ext (funext fun _ => rfl) rfl)
                · rw [dif_neg hR]; symm
                  rw [show ((ιM a).1, (0 : TL), (0 : TP)) = 0 from
                    Prod.ext (funext fun h => absurd h.1 hR) rfl, map_zero]
              · by_cases hL : 0 < l.1
                · rw [dif_pos hL]
                  exact congrArg rM (Prod.ext rfl (Prod.ext (funext fun _ => rfl) rfl))
                · rw [dif_neg hL]; symm
                  rw [show ((0 : TR), (ιM a).2.1, (0 : TP)) = 0 from
                    Prod.ext rfl (Prod.ext (funext fun h => absurd h.1 hL) rfl), map_zero]
              · by_cases hs : (D.pMid (i, l)).isSome
                · rcases Option.isSome_iff_exists.mp hs with ⟨j, hp⟩
                  let fnP : ∀ j', D.pMid (i, l) = some j' → D.obj (Sum.inr (i, l)) :=
                    fun j' hp' => rM ((0 : TR), (0 : TL), fun j'' h'' =>
                      Option.some.inj (hp'.symm.trans h''.1) ▸ D.fP (i, l) j' hp' a)
                  have hom : (match hp' : D.pMid (i, l) with
                      | none => 0 | some j' => fnP j' hp') = fnP j hp :=
                    (by
              split
              · next hp_ => cases (hp).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((hp).symm.trans hp_); rfl)
                  refine hom.trans ?_
                  exact congrArg rM (Prod.ext rfl (Prod.ext rfl
                    (funext fun j' => funext fun hp' => by
                      dsimp only; cases Option.some.inj (hp.symm.trans hp'.1); rfl)))
                · have hp : D.pMid (i, l) = none := Option.not_isSome_iff_eq_none.mp hs
                  let fnP : ∀ j', D.pMid (i, l) = some j' → D.obj (Sum.inr (i, l)) :=
                    fun j' hp' => rM ((0 : TR), (0 : TL), fun j'' h'' =>
                      Option.some.inj (hp'.symm.trans h''.1) ▸ D.fP (i, l) j' hp' a)
                  have hom : (match hp' : D.pMid (i, l) with
                      | none => 0 | some j' => fnP j' hp') = 0 :=
                    (by
              split
              · rfl
              · next _ hp_ => cases (hp).symm.trans hp_)
                  refine hom.trans ?_; symm
                  rw [show ((0 : TR), (0 : TL), (ιM a).2.2) = 0 from
                    Prod.ext rfl (Prod.ext rfl (funext fun _ => funext fun h => by
                      cases hp.symm.trans h.1)), map_zero])
            Function.bijective_id
        rcases (D.splitLocal (Sum.inr (sh i 1, l))).2 with ⟨Nrad, _, hNnil, hsp⟩
        have hsup : LinearMap.range πpost ⊔ Submodule.span K {LinearMap.id} = ⊤ := by
          rw [eq_top_iff]; intro g _
          rcases hsp g with ⟨c, hnu⟩
          let E_v := Module.End A (D.obj (Sum.inr (sh i 1, l)))
          have hmem : (g : E_v) - algebraMap K E_v c ∈ LinearMap.range πpost :=
            hrange_π _ fun hbij => by
              rcases hNnil _ hnu with ⟨m, hm⟩
              have hb : Function.Bijective (((g : E_v) - algebraMap K E_v c) ^ m) := by
                clear hm; induction m with
                | zero => exact Function.bijective_id
                | succ m ih => rw [pow_succ']; exact hbij.comp ih
              have _ := (D.splitLocal (Sum.inr (sh i 1, l))).1
              exact (one_ne_zero : (1 : Module.End A (D.obj (Sum.inr (sh i 1, l)))) ≠ 0)
                (LinearMap.ext fun z => by
                  rcases hb.2 z with ⟨w, rfl⟩
                  change ((g - algebraMap K _ c) ^ m) w = 0; rw [hm]; rfl)
          rw [show g = (g - algebraMap K _ c) + c • LinearMap.id by
            ext z; simp [Algebra.algebraMap_eq_smul_one]]
          exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.subset_span rfl))
        have hinf : LinearMap.range πpost ⊓ Submodule.span K {LinearMap.id} = ⊥ := by
          rw [eq_bot_iff]; intro g ⟨hg1, hg2⟩
          rcases Submodule.mem_span_singleton.mp hg2 with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [hc] using (LinearMap.range πpost).smul_mem c⁻¹ hg1) hnot_id
        have hid_ne : (LinearMap.id : Module.End A (D.obj (Sum.inr (sh i 1, l)))) ≠ 0 := by
          have _ := (D.splitLocal (Sum.inr (sh i 1, l))).1; exact one_ne_zero
        have hfr := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range πpost) (Submodule.span K {LinearMap.id})
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero, finrank_span_singleton hid_ne] at hfr
        omega
      · rw [if_neg hx]
        have htop : LinearMap.range πpost = ⊤ := eq_top_iff.mpr fun g _ =>
          hrange_π g (hnot_bij_ne hx g)
        rw [htop, finrank_top, sub_self]
    have hrn := LinearMap.finrank_range_add_finrank_ker πpost
    rw [hrk_ker] at hrn
    have hpi_rk : ∀ {P : Prop} [Decidable P] (Y : P → Fin e ⊕ (Fin e × Fin h)),
        Module.finrank K (D.obj x →ₗ[A] ∀ hp : PLift P, D.obj (Y hp.1)) =
          if hp : P then Module.finrank K (D.obj x →ₗ[A] D.obj (Y hp)) else 0 := fun {P} _ Y => by
      split_ifs with hp
      · exact LinearEquiv.finrank_eq (R := K)
          { toFun := fun f => (LinearMap.proj (R := A) (PLift.up hp)).comp f
            invFun := fun g =>
              ({ toFun := fun z h' => g z
                 map_add' := fun a b => funext fun _ => map_add g a b
                 map_smul' := fun r a => funext fun _ => map_smul g r a } :
                D.obj x →ₗ[A] ∀ h' : PLift P, D.obj (Y h'.1))
            left_inv := fun _ => LinearMap.ext fun _ => funext fun ⟨_⟩ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      · have : Subsingleton (D.obj x →ₗ[A] ∀ h' : PLift P, D.obj (Y h'.1)) :=
          ⟨fun _ _ => LinearMap.ext fun _ => funext fun ⟨h'⟩ => absurd h' hp⟩
        exact Module.finrank_zero_of_subsingleton
    have htp_rk : Module.finrank K (D.obj x →ₗ[A] TP) =
        match D.pMid (i, l) with
        | none => 0
        | some j => Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl j)) := by
      by_cases hs : (D.pMid (i, l)).isSome
      · rcases Option.isSome_iff_exists.mp hs with ⟨j, hp⟩
        have hmr : (match D.pMid (i, l) with
            | none => 0
            | some k => Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl k))) =
            Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl j)) := by rw [hp]
        rw [hmr]
        exact LinearEquiv.finrank_eq (R := K)
          { toFun := fun f =>
              ((LinearMap.proj (R := A) (PLift.up hp)).comp (LinearMap.proj (R := A) j)).comp f
            invFun := fun g =>
              ({ toFun := fun z j' hp' => Option.some.inj (hp.symm.trans hp'.1) ▸ g z
                 map_add' := fun a b => funext fun _ => funext fun hp' => by
                   cases Option.some.inj (hp.symm.trans hp'.1); exact map_add g a b
                 map_smul' := fun r a => funext fun _ => funext fun hp' => by
                   cases Option.some.inj (hp.symm.trans hp'.1); exact map_smul g r a } :
                D.obj x →ₗ[A] TP)
            left_inv := fun f => LinearMap.ext fun z => funext fun j' => funext fun hp' => by
              cases Option.some.inj (hp.symm.trans hp'.1); rfl
            right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      · have hp : D.pMid (i, l) = none := Option.not_isSome_iff_eq_none.mp hs
        have hmr : (match D.pMid (i, l) with
            | none => 0
            | some k => Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl k))) = 0 := by rw [hp]
        rw [hmr]
        have : Subsingleton (D.obj x →ₗ[A] TP) :=
          ⟨fun _ _ => LinearMap.ext fun _ => funext fun _ => funext fun h => by
            cases hp.symm.trans h.1⟩
        exact Module.finrank_zero_of_subsingleton
    have hmid_val : (Module.finrank K (D.obj x →ₗ[A] Mid) : ℤ) =
        (if hR : l.1 + 1 < h then
          (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, ⟨l.1 + 1, hR⟩))) : ℤ) else 0) +
        (if hL : 0 < l.1 then
          (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr
            (i₀, ⟨l.1 - 1, by have := l.2; omega⟩))) : ℤ) else 0) +
        (match D.pMid (i, l) with
          | none => 0
          | some j => (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl j)) : ℤ)) := by
      have eqP : (D.obj x →ₗ[A] Mid) ≃ₗ[K]
          (D.obj x →ₗ[A] TR) × (D.obj x →ₗ[A] TL) × (D.obj x →ₗ[A] TP) :=
        { toFun := fun f => ((LinearMap.fst A _ _).comp f,
            (LinearMap.fst A _ _).comp ((LinearMap.snd A _ _).comp f),
            (LinearMap.snd A _ _).comp ((LinearMap.snd A _ _).comp f))
          invFun := fun p => LinearMap.mk ⟨fun z => (p.1 z, p.2.1 z, p.2.2 z),
            fun a b => by simp only [map_add]; rfl⟩ fun r a => by simp only [map_smul]; rfl
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hR_rk : Module.finrank K (D.obj x →ₗ[A] TR) =
          if hR : l.1 + 1 < h then
            Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, ⟨l.1 + 1, hR⟩))) else 0 :=
        hpi_rk (fun hR => Sum.inr (i, ⟨l.1 + 1, hR⟩))
      have hL_rk : Module.finrank K (D.obj x →ₗ[A] TL) =
          if _ : 0 < l.1 then Module.finrank K (D.obj x →ₗ[A]
            D.obj (Sum.inr (i₀, ⟨l.1 - 1, by have := l.2; omega⟩))) else 0 := by
        refine (hpi_rk (fun _ : 0 < l.1 =>
          Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))).trans ?_
        rw [him1_sh i₀]
      have hsum3 : Module.finrank K (D.obj x →ₗ[A] Mid) =
          (if hR : l.1 + 1 < h then
            Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, ⟨l.1 + 1, hR⟩))) else 0) +
          ((if _ : 0 < l.1 then Module.finrank K (D.obj x →ₗ[A]
            D.obj (Sum.inr (i₀, ⟨l.1 - 1, by have := l.2; omega⟩))) else 0) +
           (match D.pMid (i, l) with
            | none => 0
            | some j => Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inl j)))) := by
        rw [LinearEquiv.finrank_eq eqP, Module.finrank_prod, Module.finrank_prod,
          hR_rk, hL_rk, htp_rk]
      have hcast : ∀ (a b c : ℕ), ((a + (b + c) : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) + (c : ℤ) :=
        fun _ _ _ => by omega
      rw [hsum3, hcast]; congr 1; · congr 1 <;> (split_ifs <;> rfl)
      · cases D.pMid (i, l) <;> rfl
    have hhv : Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (sh i 1, l))) =
        Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i₀, l))) := by rw [hv_eq]
    have hcod' : (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i₀, l))) : ℤ) -
        (if x = Sum.inr (i₀, l) then 1 else 0) =
        (Module.finrank K (D.obj x →ₗ[A] Mid) : ℤ) -
        (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, l))) : ℤ) := by
      have h1 := hcodim; rw [hhv] at h1
      have h2 : (if x = Sum.inr (sh i 1, l) then (1 : ℤ) else 0) =
          (if x = Sum.inr (i₀, l) then 1 else 0) := by rw [hv_eq]
      have h3 : (Module.finrank K (LinearMap.range πpost) : ℤ) +
          (Module.finrank K (D.obj x →ₗ[A] D.obj (Sum.inr (i, l))) : ℤ) =
          (Module.finrank K (D.obj x →ₗ[A] Mid) : ℤ) := by exact_mod_cast hrn
      linarith [h1, h2, h3]
    exact meshCartan_sum (fun z => Module.finrank K (D.obj x →ₗ[A] D.obj z))
      (D.pMid (i, l)) i i₀ l (if x = Sum.inr (i₀, l) then 1 else 0)
      (fun j => hsh_im1 j i₀) (Module.finrank K (D.obj x →ₗ[A] Mid)) hcod' hmid_val
  exact hcartan_mesh

lemma MeshTubeData.mkRadSeq {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (_hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModA
    ∀ x : Fin e ⊕ (Fin e × Fin h),
      ∃ (m n : ℕ) (mid : Fin m → Fin e ⊕ (Fin e × Fin h))
        (cok : Fin n → Fin e ⊕ (Fin e × Fin h))
        (ι : D.obj x →ₗ[A] ∀ a : Fin m, D.obj (mid a))
        (π : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] ∀ b : Fin n, D.obj (cok b)),
        Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι ∧
        ∀ (y : Fin e ⊕ (Fin e × Fin h)) (g : D.obj x →ₗ[A] D.obj y),
          ¬ Function.Bijective g ↔
            ∃ f : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] D.obj y, f.comp ι = g := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, hnot_bij_comp_mid, hmesh_not_split⟩
  -- Helper packaging an optional `R`, optional `L`, and finite list of projectives `ps` into `Fin
  -- m`.
  let packMid : Option (Fin e × Fin h) → Option (Fin e × Fin h) → List (Fin e) →
      Σ m : ℕ, (Fin m → Fin e ⊕ (Fin e × Fin h)) := fun oR oL ps =>
    let L : List (Fin e ⊕ (Fin e × Fin h)) :=
      (oR.toList.map Sum.inr) ++ (oL.toList.map Sum.inr) ++ (ps.map Sum.inl)
    ⟨L.length, fun a => L.get a⟩
  let castD : ∀ {x y : Fin e ⊕ (Fin e × Fin h)}, x = y → D.obj x → D.obj y
    | _, _, rfl, z => z
  have hcastD_add : ∀ {x y} (p : x = y) (a b : D.obj x),
      castD p (a + b) = castD p a + castD p b := by rintro _ _ rfl _ _; rfl
  have hcastD_smul : ∀ {x y} (p : x = y) (r : A) (a : D.obj x),
      castD p (r • a) = r • castD p a := by rintro _ _ rfl _ _; rfl
  have hcastD_inv : ∀ {x y} (p : x = y) (q : y = x) (a : D.obj x),
      castD q (castD p a) = a := by intro _ _ p q _; subst p; rfl
  let joinPi : ∀ {k₁ k₂ : ℕ} (ix₁ : Fin k₁ → Fin e ⊕ (Fin e × Fin h))
      (ix₂ : Fin k₂ → Fin e ⊕ (Fin e × Fin h)),
      ((∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) ≃ₗ[A]
        ∀ c : Fin (k₁ + k₂), D.obj (Fin.addCases ix₁ ix₂ c) := fun {k₁ k₂} ix₁ ix₂ =>
    have hL : ∀ (c : Fin (k₁ + k₂)) (hc : c.1 < k₁),
        ix₁ ⟨c.1, hc⟩ = Fin.addCases ix₁ ix₂ c := fun c hc =>
      (Fin.addCases_left (⟨c.1, hc⟩ : Fin k₁)).symm.trans
        (congrArg (Fin.addCases ix₁ ix₂) (Fin.ext rfl))
    have hR : ∀ (c : Fin (k₁ + k₂)) (hc : ¬ c.1 < k₁),
        ix₂ ⟨c.1 - k₁, by omega⟩ = Fin.addCases ix₁ ix₂ c := fun c hc =>
      (Fin.addCases_right (⟨c.1 - k₁, by omega⟩ : Fin k₂)).symm.trans
        (congrArg (Fin.addCases ix₁ ix₂) (Fin.ext (by dsimp; omega)))
    { toFun := fun p c =>
        if hc : c.1 < k₁ then castD (hL c hc) (p.1 ⟨c.1, hc⟩)
        else castD (hR c hc) (p.2 ⟨c.1 - k₁, by omega⟩)
      invFun := fun f =>
        (fun a => castD (Fin.addCases_left a) (f (Fin.castAdd k₂ a)),
         fun b => castD (Fin.addCases_right b) (f (Fin.natAdd k₁ b)))
      left_inv := fun p => Prod.ext
        (funext fun a => by
          exact (congrArg (castD (Fin.addCases_left a)) (dif_pos a.2)).trans (hcastD_inv _ _ _))
        (funext fun b => by
          have hnn : ¬ (Fin.natAdd k₁ b).1 < k₁ := by dsimp; omega
          exact (congrArg (castD (Fin.addCases_right b)) (dif_neg hnn)).trans (by
            have hb : (⟨(Fin.natAdd k₁ b).1 - k₁, by dsimp; omega⟩ : Fin k₂) = b :=
              Fin.ext (by dsimp; omega)
            exact (show ∀ (b' : Fin k₂) (e : b' = b) q1 q2,
                castD q2 (castD q1 (p.2 b')) = p.2 b from
              by rintro _ rfl q1 q2; exact hcastD_inv q1 q2 _) _ hb _ _))
      right_inv := fun f => funext fun c => by
        dsimp only
        by_cases hc : c.1 < k₁
        · rw [dif_pos hc]; exact hcastD_inv _ _ _
        · rw [dif_neg hc]
          have he : Fin.natAdd k₁ ⟨c.1 - k₁, by omega⟩ = c := Fin.ext (by dsimp; omega)
          exact (show ∀ (c' : Fin (k₁ + k₂)) (ec : c' = c) q1 q2,
              castD q2 (castD q1 (f c')) = f c from
            by rintro _ rfl q1 q2; exact hcastD_inv q1 q2 _) _ he _ _
      map_add' := fun p q => funext fun c => by
        let fn (z : (∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) :
            D.obj (Fin.addCases ix₁ ix₂ c) :=
          if hc : c.1 < k₁ then castD (hL c hc) (z.1 ⟨c.1, hc⟩)
          else castD (hR c hc) (z.2 ⟨c.1 - k₁, by omega⟩)
        change fn (p + q) = fn p + fn q
        dsimp only [fn]
        by_cases hc : c.1 < k₁
        · rw [dif_pos hc, dif_pos hc, dif_pos hc]; exact hcastD_add _ (p.1 _) (q.1 _)
        · rw [dif_neg hc, dif_neg hc, dif_neg hc]; exact hcastD_add _ (p.2 _) (q.2 _)
      map_smul' := fun r p => funext fun c => by
        let fn (z : (∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) :
            D.obj (Fin.addCases ix₁ ix₂ c) :=
          if hc : c.1 < k₁ then castD (hL c hc) (z.1 ⟨c.1, hc⟩)
          else castD (hR c hc) (z.2 ⟨c.1 - k₁, by omega⟩)
        change fn (r • p) = r • fn p
        dsimp only [fn]
        by_cases hc : c.1 < k₁
        · rw [dif_pos hc, dif_pos hc]; exact hcastD_smul _ r (p.1 _)
        · rw [dif_neg hc, dif_neg hc]; exact hcastD_smul _ r (p.2 _) }
  -- Proof-irrelevant conditional summands `∀ hp : P, D.obj (z hp)` and `∀ j, pMid u = some j → _`.
  have packProp : ∀ (P : Prop) (z : P → Fin e ⊕ (Fin e × Fin h)),
      ∃ (k : ℕ) (ix : Fin k → Fin e ⊕ (Fin e × Fin h)),
        Subsingleton (Fin k) ∧ (∀ a, ∃ hp : P, ix a = z hp) ∧
        Nonempty ((∀ hp : PLift P, D.obj (z hp.1)) ≃ₗ[A]
          ∀ a : Fin k, D.obj (ix a)) := fun P z => by
    by_cases hp : P
    · exact ⟨1, fun _ => z hp, inferInstance, fun _ => ⟨hp, rfl⟩,
        ⟨{ toFun := fun f _ => f ⟨hp⟩, invFun := fun g _ => g 0,
           left_inv := fun _ => funext fun ⟨_⟩ => rfl,
           right_inv := fun g => funext fun a => congrArg g (Subsingleton.elim 0 a),
           map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩⟩
    · exact ⟨0, Fin.elim0, inferInstance, fun a => Fin.elim0 a,
        ⟨{ toFun := fun _ a => Fin.elim0 a, invFun := fun _ hp' => False.elim (hp hp'.1),
           left_inv := fun _ => funext fun hp' => False.elim (hp hp'.1),
           right_inv := fun g => funext fun a => Fin.elim0 a,
           map_add' := fun _ _ => funext fun a => Fin.elim0 a,
           map_smul' := fun _ _ => funext fun a => Fin.elim0 a }⟩⟩
  have packPMid : ∀ u : Fin e × Fin h,
      ∃ (k : ℕ) (ix : Fin k → Fin e ⊕ (Fin e × Fin h)),
        (∀ a, ∃ j, ix a = Sum.inl j) ∧
        Nonempty ((∀ j, PLift (D.pMid u = some j) → D.obj (Sum.inl j)) ≃ₗ[A]
          ∀ a : Fin k, D.obj (ix a)) := fun u => by
    by_cases hs : (D.pMid u).isSome
    · rcases Option.isSome_iff_exists.mp hs with ⟨j₀, hpm⟩
      exact ⟨1, fun _ => Sum.inl j₀, fun _ => ⟨j₀, rfl⟩,
        ⟨{ toFun := fun f _ => f j₀ ⟨hpm⟩
           invFun := fun g j h' => castD (congrArg Sum.inl (Option.some.inj (hpm.symm.trans h'.1)))
             (g 0)
           left_inv := fun f => funext fun j => funext fun h' => by
             cases Option.some.inj (hpm.symm.trans h'.1); rfl
           right_inv := fun g => funext fun a => by
             cases Subsingleton.elim a 0; rfl
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }⟩⟩
    · have hpm : D.pMid u = none := Option.not_isSome_iff_eq_none.mp hs
      exact ⟨0, Fin.elim0, fun a => Fin.elim0 a,
        ⟨{ toFun := fun _ a => Fin.elim0 a
           map_add' := fun _ _ => funext fun a => Fin.elim0 a
           map_smul' := fun _ _ => funext fun a => Fin.elim0 a
           invFun := fun _ _ h' => by cases hpm.symm.trans h'.1
           left_inv := fun _ => funext fun _ => funext fun h' => by cases hpm.symm.trans h'.1
           right_inv := fun _ => funext fun a => Fin.elim0 a }⟩⟩
  -- Construct `radSeq` for every indecomposable `x : Fin e ⊕ (Fin e × Fin h)`:
  have hradSeq : ∀ x : Fin e ⊕ (Fin e × Fin h),
      ∃ (m n : ℕ) (mid : Fin m → Fin e ⊕ (Fin e × Fin h))
        (cok : Fin n → Fin e ⊕ (Fin e × Fin h))
        (ι : D.obj x →ₗ[A] ∀ a : Fin m, D.obj (mid a))
        (π : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] ∀ b : Fin n, D.obj (cok b)),
        Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι ∧
        ∀ (y : Fin e ⊕ (Fin e × Fin h)) (g : D.obj x →ₗ[A] D.obj y),
          ¬ Function.Bijective g ↔
            ∃ f : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] D.obj y, f.comp ι = g := by
    rintro (j | ⟨i, l⟩)
    · rcases D.radProj j with ⟨u, π₀, hsurj, hfac⟩
      refine ⟨1, 0, fun _ => Sum.inr u, Fin.elim0,
        { toFun := fun z _ => π₀ z
          map_add' := fun _ _ => funext fun _ => map_add π₀ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul π₀ _ _ },
        0, fun _ => ⟨0, funext fun t => Fin.elim0 t⟩, ?_, fun y g => ⟨fun hnb => ?_, ?_⟩⟩
      · ext v; simp only [LinearMap.mem_ker, LinearMap.zero_apply, true_iff, LinearMap.mem_range]
        rcases hsurj (v 0) with ⟨z, hz⟩
        exact ⟨z, funext fun t => Subsingleton.elim t 0 ▸ hz⟩
      · rcases hfac y g hnb with ⟨f, rfl⟩; exact ⟨f.comp (LinearMap.proj 0), rfl⟩
      · rintro ⟨f, rfl⟩
        intro hbij
        refine hnot_bij_comp_mid
          (f.comp (LinearMap.single A (fun _ : Fin 1 => D.obj (Sum.inr u)) 0))
          π₀ (Or.inr (hnot_bij_ne (by simp) π₀)) ?_
        have heq :
            (f.comp (LinearMap.single A (fun _ : Fin 1 => D.obj (Sum.inr u)) 0)).comp π₀ =
            f.comp ({ toFun := fun z _ => π₀ z
                      map_add' := fun _ _ => funext fun _ => map_add π₀ _ _
                      map_smul' := fun _ _ => funext fun _ => map_smul π₀ _ _ } :
              D.obj (Sum.inl j) →ₗ[A] ∀ _ : Fin 1, D.obj (Sum.inr u)) :=
          LinearMap.ext fun z => congrArg f (funext fun a => by
            rw [Subsingleton.elim a 0]
            exact (Pi.single_eq_same (M := fun _ : Fin 1 => D.obj (Sum.inr u)) 0 (π₀ z)))
        rwa [heq]
    · let TR := ∀ hR : PLift (l.1 + 1 < h), D.obj (Sum.inr (i, ⟨l.1 + 1, hR.1⟩))
      let TL := ∀ _ : PLift (0 < l.1),
        D.obj (Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
      let TP := ∀ j, PLift (D.pMid (i, l) = some j) → D.obj (Sum.inl j)
      rcases packProp (l.1 + 1 < h) (fun hR => Sum.inr (i, ⟨l.1 + 1, hR⟩))
        with ⟨kR, ixR, _, _, ⟨eR⟩⟩
      rcases packProp (0 < l.1)
        (fun _ => Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))
        with ⟨kL, ixL, _, _, ⟨eL⟩⟩
      rcases packPMid (i, l) with ⟨kP, ixP, _, ⟨eP⟩⟩
      let ixLP : Fin (kL + kP) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
      let ixM : Fin (kR + (kL + kP)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixR ixLP
      let eM : (TR × TL × TP) ≃ₗ[A] ∀ a, D.obj (ixM a) :=
        (LinearEquiv.prodCongr eR
          ((LinearEquiv.prodCongr eL eP).trans (joinPi ixL ixP))).trans (joinPi ixR ixLP)
      let ι₀ : D.obj (Sum.inr (i, l)) →ₗ[A] TR × TL × TP :=
        { toFun := fun x => (fun hR => D.fR i l ⟨l.1 + 1, hR.1⟩ rfl x,
                             fun hL => D.fL i l hL.1 x,
                             fun j hp => D.fP (i, l) j hp.1 x)
          map_add' := fun _ _ => Prod.ext (funext fun _ => map_add _ _ _)
            (Prod.ext (funext fun _ => map_add _ _ _)
              (funext fun _ => funext fun _ => map_add _ _ _))
          map_smul' := fun _ _ => Prod.ext (funext fun _ => map_smul _ _ _)
            (Prod.ext (funext fun _ => map_smul _ _ _)
              (funext fun _ => funext fun _ => map_smul _ _ _)) }
      let v : Fin e × Fin h := (sh i 1, l)
      let π₀ : (TR × TL × TP) →ₗ[A] D.obj (Sum.inr v) :=
        { toFun := fun m =>
            (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos _) (m.1 ⟨hR⟩) else 0) +
            (if hL : 0 < l.1 then
              sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩
                  l (by dsimp; omega) (m.2.1 ⟨hL⟩)) else 0) -
            (match hp : D.pMid (i, l) with | none => 0 | some j => D.gP (i, l) j hp (m.2.2 j ⟨hp⟩))
          map_add' := fun m₁ m₂ => by
            let rF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (m.1 ⟨hR⟩) else 0
            let lF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) (m.2.1 ⟨hL⟩))
              else 0
            let pF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              match hp : D.pMid (i, l) with | none => 0 | some j => D.gP (i, l) j hp (m.2.2 j ⟨hp⟩)
            change rF (m₁ + m₂) + lF (m₁ + m₂) - pF (m₁ + m₂) =
              (rF m₁ + lF m₁ - pF m₁) + (rF m₂ + lF m₂ - pF m₂)
            dsimp only [rF, lF, pF, Prod.fst_add, Prod.snd_add, Pi.add_apply]
            have h1 : (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1)
                (m₁.1 ⟨hR⟩ + m₂.1 ⟨hR⟩) else (0 : D.obj (Sum.inr v))) =
              (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (m₁.1 ⟨hR⟩)
                else (0 : D.obj (Sum.inr v))) +
              (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (m₂.1 ⟨hR⟩)
                else (0 : D.obj (Sum.inr v))) :=
              by split_ifs <;> simp [map_add]
            have h2 : (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                  (m₁.2.1 ⟨hL⟩ + m₂.2.1 ⟨hL⟩)) else 0) =
              (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                  (m₁.2.1 ⟨hL⟩)) else 0) +
              (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                  (m₂.2.1 ⟨hL⟩)) else 0) := by split_ifs <;> simp [map_add]
            have h3 : (match hp : D.pMid (i, l) with
                | none => (0 : D.obj (Sum.inr v))
                | some j => D.gP (i, l) j hp (m₁.2.2 j ⟨hp⟩ + m₂.2.2 j ⟨hp⟩)) =
              (match hp : D.pMid (i, l) with
                | none => 0 | some j => D.gP (i, l) j hp (m₁.2.2 j ⟨hp⟩)) +
              (match hp : D.pMid (i, l) with
                | none => 0 | some j => D.gP (i, l) j hp (m₂.2.2 j ⟨hp⟩)) := by
              split
              · exact (add_zero 0).symm
              · next j hp => exact (D.gP (i, l) j hp).map_add _ _
            have h0 : rF (m₁ + m₂) + lF (m₁ + m₂) - pF (m₁ + m₂) =
                (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1)
                  (m₁.1 ⟨hR⟩ + m₂.1 ⟨hR⟩) else 0) +
                (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                  (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                    (m₁.2.1 ⟨hL⟩ + m₂.2.1 ⟨hL⟩)) else 0) -
                (match hp : D.pMid (i, l) with
                  | none => 0
                  | some j => D.gP (i, l) j hp (m₁.2.2 j ⟨hp⟩ + m₂.2.2 j ⟨hp⟩)) :=
              congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl rfl) (by dsimp only [pF]; split <;> rfl)
            exact h0.trans (by rw [h1, h2, h3]; abel)
          map_smul' := fun r m => by
            let rF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (m.1 ⟨hR⟩) else 0
            let lF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) (m.2.1 ⟨hL⟩))
              else 0
            let pF (m : TR × TL × TP) : D.obj (Sum.inr (sh i 1, l)) :=
              match hp : D.pMid (i, l) with | none => 0 | some j => D.gP (i, l) j hp (m.2.2 j ⟨hp⟩)
            change rF (r • m) + lF (r • m) - pF (r • m) = r • (rF m + lF m - pF m)
            dsimp only [rF, lF, pF, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
            have h1 : (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1)
                (r • m.1 ⟨hR⟩) else (0 : D.obj (Sum.inr v))) =
              r • (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1)
                (m.1 ⟨hR⟩) else (0 : D.obj (Sum.inr v))) := by split_ifs <;> simp [map_smul]
            have h2 : (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                  (r • m.2.1 ⟨hL⟩)) else 0) =
              r • (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                  (m.2.1 ⟨hL⟩)) else 0) := by split_ifs <;> simp [map_smul]
            have h3 : (match hp : D.pMid (i, l) with
                | none => (0 : D.obj (Sum.inr v))
                | some j => D.gP (i, l) j hp (r • m.2.2 j ⟨hp⟩)) =
              r • (match hp : D.pMid (i, l) with
                | none => 0 | some j => D.gP (i, l) j hp (m.2.2 j ⟨hp⟩)) := by
              split
              · exact (smul_zero r).symm
              · next j hp => exact (D.gP (i, l) j hp).map_smul r _
            have h0 : rF (r • m) + lF (r • m) - pF (r • m) =
                (if hR : l.1 + 1 < h then D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1)
                  (r • m.1 ⟨hR⟩) else 0) +
                (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                  (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega)
                    (r • m.2.1 ⟨hL⟩)) else 0) -
                (match hp : D.pMid (i, l) with
                  | none => 0
                  | some j => D.gP (i, l) j hp (r • m.2.2 j ⟨hp⟩)) :=
              congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl rfl) (by dsimp only [pF]; split <;> rfl)
            exact h0.trans (by rw [h1, h2, h3, smul_sub, smul_add]) }
      let eC : D.obj (Sum.inr v) ≃ₗ[A] ∀ _ : Fin 1, D.obj (Sum.inr v) :=
        { toFun := fun z _ => z, invFun := fun f => f 0, left_inv := fun _ => rfl,
          right_inv := fun f => funext fun a => congrArg f (Subsingleton.elim 0 a),
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      refine ⟨_, 1, ixM, fun _ => Sum.inr v, eM.toLinearMap.comp ι₀,
        eC.toLinearMap.comp (π₀.comp eM.symm.toLinearMap),
        fun c => by
          rcases D.mesh_surj i l (c 0) with ⟨yR, yL, yP, hy⟩
          let m0 : TR × TL × TP := (fun hR => yR hR.1, fun hL => yL hL.1, fun j hp => yP j hp.1)
          refine ⟨eM m0, funext fun t => ?_⟩
          cases Subsingleton.elim t 0
          change π₀ (eM.symm (eM m0)) = c 0; rw [eM.symm_apply_apply, ← hy]
          dsimp only [π₀, m0, LinearMap.coe_mk, AddHom.coe_mk]
          refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) (by split <;> rfl)
          by_cases hL : 0 < l.1
          · rw [dif_pos hL, dif_pos hL]; dsimp only [sgn]
            by_cases hb : D.meshNeg (i, l) = true
            · rw [if_pos hb, if_pos hb]; rfl
            · rw [if_neg hb, if_neg hb]; rfl
          · rw [dif_neg hL, dif_neg hL],
        ?_, fun y g => ⟨fun hnb => ?_, fun ⟨f, hf⟩ => ?_⟩⟩
      · ext m; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply]
        refine ⟨fun hm => ?_, fun ⟨x, hx⟩ => ?_⟩
        · have h0 : π₀ (eM.symm m) = 0 := congrFun hm 0
          rcases D.mesh_exact i l (fun hR => (eM.symm m).1 ⟨hR⟩)
            (fun hL => (eM.symm m).2.1 ⟨hL⟩) (fun j hp => (eM.symm m).2.2 j ⟨hp⟩) (by
              dsimp only [π₀, LinearMap.coe_mk, AddHom.coe_mk] at h0
              have hr0 : (if hR : l.1 + 1 < h then
                  D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) ((eM.symm m).1 ⟨hR⟩)
                  else (0 : D.obj (Sum.inr v))) =
                  (if hR : l.1 + 1 < h then
                    D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) ((eM.symm m).1 { down := hR })
                  else (0 : D.obj (Sum.inr v))) := rfl
              have hp0 : (match hp : D.pMid (i, l) with
                  | none => (0 : D.obj (Sum.inr v))
                  | some j => D.gP (i, l) j hp ((eM.symm m).2.2 j ⟨hp⟩)) =
                  (match hp : D.pMid (i, l) with
                  | none => (0 : D.obj (Sum.inr v))
                  | some j => D.gP (i, l) j hp ((eM.symm m).2.2 j { down := hp })) := rfl
              have hl0 : (if hL : 0 < l.1 then
                  let w := D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l
                    (by dsimp; omega) ((eM.symm m).2.1 ⟨hL⟩)
                  if D.meshNeg (i, l) then -w else w else 0) =
                  (if hL : 0 < l.1 then sgn (D.meshNeg (i, l))
                    (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l
                      (by dsimp; omega) ((eM.symm m).2.1 { down := hL })) else 0) := by
                by_cases hL : 0 < l.1
                · rw [dif_pos hL, dif_pos hL]; cases D.meshNeg (i, l) <;> rfl
                · rw [dif_neg hL, dif_neg hL]
              exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) hr0 hl0) hp0).trans h0)
            with ⟨x, hR, hL, hP⟩
          refine ⟨x, eM.symm.injective ?_⟩
          change eM.symm (eM (ι₀ x)) = eM.symm m; rw [eM.symm_apply_apply]
          exact Prod.ext (funext fun ⟨r⟩ => hR r) (Prod.ext (funext fun ⟨r⟩ => hL r)
            (funext fun j => funext fun ⟨r⟩ => hP j r))
        · rw [← hx]; ext t; change π₀ (eM.symm (eM (ι₀ x))) = 0; rw [eM.symm_apply_apply]
          rw [← D.mesh_comp i l x]; dsimp only [π₀, ι₀, LinearMap.coe_mk, AddHom.coe_mk]
          refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) (by split <;> rfl)
          by_cases hL : 0 < l.1
          · rw [dif_pos hL, dif_pos hL]; dsimp only [sgn]
            by_cases hb : D.meshNeg (i, l) = true
            · rw [if_pos hb, if_pos hb]; rfl
            · rw [if_neg hb, if_neg hb]; rfl
          · rw [dif_neg hL, dif_neg hL]
      · rcases D.mesh_left i l y g hnb with ⟨αR, αL, αP, hα⟩
        let f₀ : (TR × TL × TP) →ₗ[A] D.obj y :=
          (if hR : l.1 + 1 < h then (αR hR).comp (LinearMap.proj (PLift.up hR)) else 0).comp
            (LinearMap.fst A TR (TL × TP)) +
          (if hL : 0 < l.1 then (αL hL).comp (LinearMap.proj ⟨hL⟩) else 0).comp
            ((LinearMap.fst A TL TP).comp (LinearMap.snd A TR (TL × TP))) +
          (match hp : D.pMid (i, l) with
            | none => (0 : TP →ₗ[A] D.obj y)
            | some j => (αP j hp).comp
                ({ toFun := fun (p : TP) => p j ⟨hp⟩, map_add' := fun _ _ => rfl,
                   map_smul' := fun _ _ => rfl } : TP →ₗ[A] D.obj (Sum.inl j))).comp
            ((LinearMap.snd A TL TP).comp (LinearMap.snd A TR (TL × TP)))
        refine ⟨f₀.comp eM.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
        change f₀ (eM.symm (eM (ι₀ x))) = g x; rw [eM.symm_apply_apply]
        rw [← hα x]; dsimp only [f₀, ι₀, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.coe_mk, AddHom.coe_mk]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · split_ifs <;> rfl
        · split_ifs <;> rfl
        · split <;> rfl
      · let f₀ : (TR × TL × TP) →ₗ[A] D.obj y := f.comp eM.toLinearMap
        exact hmesh_not_split i l y
          (fun hR => f₀.comp ((LinearMap.inl A _ _).comp (LinearMap.pi fun _ => LinearMap.id)))
          (fun hL => f₀.comp (((LinearMap.inr A _ _).comp (LinearMap.inl A _ _)).comp
            (LinearMap.pi fun _ => LinearMap.id)))
          (fun j hp => f₀.comp
            ({ toFun := fun z => (0, 0, fun j' (hp' : PLift (D.pMid (i, l) = some j')) =>
                castD (congrArg Sum.inl (Option.some.inj (hp.symm.trans hp'.1))) z)
               map_add' := fun a b => Prod.ext (funext fun _ => (add_zero _).symm)
                (Prod.ext (funext fun _ => (add_zero _).symm)
                  (funext fun _ => funext fun _ => hcastD_add _ a b))
               map_smul' := fun r a => Prod.ext (funext fun _ => (smul_zero r).symm)
                (Prod.ext (funext fun _ => (smul_zero r).symm)
                (funext fun j' => funext fun hp' =>
                  (show ∀ {x y} (q : x = y) (u : D.obj x), castD q (r • u) = r • castD q u from by
                    rintro _ _ rfl _; rfl) _ a)) } : D.obj (Sum.inl j) →ₗ[A] _))
          g fun x => by
            rw [← hf]; change _ = f₀ (ι₀ x)
            have h1 : (if hR : l.1 + 1 < h then
                (fun _ : PLift (l.1 + 1 < h) =>
                  D.fR i l ⟨l.1 + 1, hR⟩ rfl x, (0 : TL), (0 : TP)) else 0) =
              ((ι₀ x).1, 0, 0) := by
              split_ifs with hR
              · rfl
              · exact Prod.ext (funext fun h' => absurd h'.1 hR) rfl
            have h2 : (if hL : 0 < l.1 then
                ((0 : TR), fun _ : PLift (0 < l.1) => D.fL i l hL x, (0 : TP)) else 0) =
              (0, (ι₀ x).2.1, 0) := by
              split_ifs with hL
              · rfl
              · exact Prod.ext rfl (Prod.ext (funext fun h' => absurd h'.1 hL) rfl)
            have h3 : (match hp : D.pMid (i, l) with
                | none => ((0 : TR), (0 : TL), (0 : TP))
                | some j => (0, 0, fun j' hp' =>
                    castD (congrArg Sum.inl (Option.some.inj (hp.symm.trans hp'.1)))
                      (D.fP (i, l) j hp x))) = (0, 0, (ι₀ x).2.2) := by
              split
              · next hp => exact Prod.ext rfl (Prod.ext rfl (funext fun _ => funext fun h' => by
                  cases hp.symm.trans h'.1))
              · next j hp => exact Prod.ext rfl (Prod.ext rfl (funext fun j' => funext fun hp' => by
                  cases Option.some.inj (hp.symm.trans hp'.1); rfl))
            have hsplit : (if hR : l.1 + 1 < h then f₀ (fun _ => D.fR i l ⟨l.1 + 1, hR⟩ rfl x, 0,
              0) else 0) +
              (if hL : 0 < l.1 then f₀ (0, fun _ => D.fL i l hL x, 0) else 0) +
              (match hp : D.pMid (i, l) with
                | none => 0
                | some j => f₀ (0, 0, fun j' hp' =>
                    castD (congrArg Sum.inl (Option.some.inj (hp.symm.trans hp'.1)))
                      (D.fP (i, l) j hp x))) =
              f₀ ((ι₀ x).1, 0, 0) + f₀ (0, (ι₀ x).2.1, 0) + f₀ (0, 0, (ι₀ x).2.2) := by
              rw [← h1, ← h2, ← h3]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
              · split_ifs <;> simp only [map_zero]
              · split_ifs <;> simp only [map_zero]
              · split
                · exact (map_zero f₀).symm
                · rfl
            have hlhs :
                (if hR : l.1 + 1 < h then
                  (f₀.comp ((LinearMap.inl A _ _).comp (LinearMap.pi fun _ => LinearMap.id)))
                    (D.fR i l ⟨l.1 + 1, hR⟩ rfl x) else 0) +
                (if hL : 0 < l.1 then
                  (f₀.comp (((LinearMap.inr A _ _).comp (LinearMap.inl A _ _)).comp
                    (LinearMap.pi fun _ => LinearMap.id)))
                    (D.fL i l hL x) else 0) +
                (match hp : D.pMid (i, l) with
                | none => 0
                | some j => f₀ (0, 0, fun j' (hp' : PLift (D.pMid (i, l) = some j')) =>
                    castD (congrArg Sum.inl (Option.some.inj (hp.symm.trans hp'.1)))
                      (D.fP (i, l) j hp x))) =
                f₀ ((ι₀ x).1, 0, 0) + f₀ (0, (ι₀ x).2.1, 0) + f₀ (0, 0, (ι₀ x).2.2) := by
              rw [← hsplit]
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
              · by_cases hR : l.1 + 1 < h
                · rw [dif_pos hR, dif_pos hR]; rfl
                · rw [dif_neg hR, dif_neg hR]
              · by_cases hL : 0 < l.1
                · rw [dif_pos hL, dif_pos hL]; rfl
                · rw [dif_neg hL, dif_neg hL]
            refine hlhs.trans ?_
            rw [← map_add, ← map_add]; congr 1
            exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  exact hradSeq

private noncomputable def MeshTubeData.fR_it {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h) (i : Fin e) (l : Fin h) (d : ℕ) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (hd : l.1 + d < h),
      D.obj (Sum.inr (i, l)) →ₗ[A] D.obj (Sum.inr (i, ⟨l.1 + d, hd⟩)) :=
  let _ := D.instAG; let _ := D.instModA
  Nat.rec (fun _ => LinearMap.id)
    (fun d ih hd => (D.fR i ⟨l.1 + d, by omega⟩ ⟨l.1 + (d + 1), hd⟩
      (by dsimp; omega)).comp (ih (by omega))) d

private noncomputable def MeshTubeData.castInr {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h) :
    let _ := D.instAG; let _ := D.instModA
    ∀ {u v : Fin e × Fin h}, u = v → (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v))
  | _, _, rfl => let _ := D.instAG; let _ := D.instModA; LinearEquiv.refl A _

private noncomputable def MeshTubeData.fL_it {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h) (i : Fin e) (l : Fin h) (d : ℕ) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (_ : d ≤ l.1),
      D.obj (Sum.inr (i, l)) →ₗ[A]
        D.obj (Sum.inr (⟨(i.1 + d) % e, Nat.mod_lt _ D.he⟩, ⟨l.1 - d, by have := l.2; omega⟩)) :=
  let _ := D.instAG; let _ := D.instModA
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ j : Fin e, sh j 0 = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  have hsh_add : ∀ (j : Fin e) a b, sh (sh j a) b = sh j (a + b) := fun j a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  Nat.rec
    (fun _ => (D.castInr (u := (i, l)) (v := (sh i 0, ⟨l.1 - 0, l.2⟩))
      (Prod.ext (hsh0 i).symm rfl)).toLinearMap)
    (fun d ih hd =>
      have hpt : (sh (sh i d) 1, (⟨l.1 - d - 1, by have := l.2; omega⟩ : Fin h)) =
          (sh i (d + 1), ⟨l.1 - (d + 1), by have := l.2; omega⟩) :=
        Prod.ext (hsh_add i d 1) (Fin.ext (by dsimp; omega))
      (D.castInr hpt).toLinearMap.comp
        ((D.fL (sh i d) ⟨l.1 - d, by have := l.2; omega⟩ (by dsimp; omega)).comp
          (ih (by omega)))) d

private def MeshTubeData.RectOK {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (i : Fin e) (l : Fin h) (a b : ℕ) (_ha1 : 1 ≤ a) (ha2 : l.1 + a ≤ h)
    (_hb1 : 1 ≤ b) (hb2 : b ≤ l.1 + 1) : Prop :=
  let _ := D.instAG; let _ := D.instModA
  let sh : Fin e → ℕ → Fin e := fun j k => ⟨(j.1 + k) % e, Nat.mod_lt _ D.he⟩
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun c => if c then -LinearMap.id else LinearMap.id
  let RMod (j : Fin e) (r : Fin h) (d : ℕ) : Type u :=
    ∀ hR : PLift (r.1 + d < h), D.obj (Sum.inr (j, ⟨r.1 + d, hR.1⟩))
  let LMod (j : Fin e) (r : Fin h) (d : ℕ) : Type u :=
    ∀ _ : PLift (d ≤ r.1), D.obj (Sum.inr (sh j d, ⟨r.1 - d, by have := r.2; omega⟩))
  let rInt (j : Fin e) (r : Fin h) (da db : ℕ) (y : Fin e ⊕ (Fin e × Fin h)) : Prop :=
    ∀ a' < da, ∀ b' < db, (a' ≠ 0 ∨ b' ≠ 0) → b' ≤ r.1 + a' →
      ∀ hlt : r.1 + a' - b' < h, y ≠ Sum.inr (sh j b', ⟨r.1 + a' - b', hlt⟩)
  let C := D.obj (Sum.inr (sh i b, ⟨l.1 + a - b, by omega⟩))
  let ιR : D.obj (Sum.inr (i, l)) →ₗ[A] RMod i l a :=
    { toFun := fun u hR => D.fR_it i l a hR.1 u
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  let ιL : D.obj (Sum.inr (i, l)) →ₗ[A] LMod i l b :=
    { toFun := fun u hL => D.fL_it i l b hL.1 u
      map_add' := fun u₁ u₂ => funext fun hL => (D.fL_it i l b hL.1).map_add u₁ u₂
      map_smul' := fun r u => funext fun hL => (D.fL_it i l b hL.1).map_smul r u }
  ∃ (k : ℕ) (pm : Fin k → Fin e) (negR negL : Bool)
    (ιP : D.obj (Sum.inr (i, l)) →ₗ[A] ∀ t : Fin k, D.obj (Sum.inl (pm t)))
    (πP : (∀ t : Fin k, D.obj (Sum.inl (pm t))) →ₗ[A] C),
    let πR : RMod i l a →ₗ[A] C :=
      if hR : l.1 + a < h then
        (sgn negR).comp ((D.fL_it i ⟨l.1 + a, hR⟩ b (by dsimp; omega)).comp (LinearMap.proj ⟨hR⟩))
      else 0
    let πL : LMod i l b →ₗ[A] C :=
      if hL : b ≤ l.1 then
        (sgn negL).comp ((D.castInr (u := (sh i b, ⟨l.1 - b + a, by omega⟩))
          (v := (sh i b, ⟨l.1 + a - b, by omega⟩))
          (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
          ((D.fR_it (sh i b) ⟨l.1 - b, by have := l.2; omega⟩ a (by dsimp; omega)).comp
            (LinearMap.proj (R := A) (φ := fun _ : PLift (b ≤ l.1) =>
              D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩))) ⟨hL⟩)))
      else 0
    (∀ c : C, ∃ r z p, πR r + πL z + πP p = c) ∧
    (∀ u, πR (ιR u) + πL (ιL u) + πP (ιP u) = 0) ∧
    (∀ r z p, πR r + πL z + πP p = 0 → ∃ u, ιR u = r ∧ ιL u = z ∧ ιP u = p) ∧
    (∀ y, rInt i l a b y → ∀ g : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y,
      ¬ Function.Bijective g →
      ∃ (αR : RMod i l a →ₗ[A] D.obj y) (αL : LMod i l b →ₗ[A] D.obj y)
        (αP : (∀ t, D.obj (Sum.inl (pm t))) →ₗ[A] D.obj y),
        ∀ u, αR (ιR u) + αL (ιL u) + αP (ιP u) = g u)

private def MeshTubeData.castD {K A : Type u} [Field K] [Ring A] [Algebra K A] {e h : ℕ}
    (D : MeshTubeData K A e h) : ∀ {x y : Fin e ⊕ (Fin e × Fin h)}, x = y → D.obj x → D.obj y
  | _, _, rfl, z => z

private noncomputable def MeshTubeData.joinPi {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {e h : ℕ} (D : MeshTubeData K A e h) {k₁ k₂ : ℕ}
    (ix₁ : Fin k₁ → Fin e ⊕ (Fin e × Fin h)) (ix₂ : Fin k₂ → Fin e ⊕ (Fin e × Fin h)) :
    let _ := D.instAG; let _ := D.instModA
    ((∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) ≃ₗ[A]
      ∀ c : Fin (k₁ + k₂), D.obj (Fin.addCases ix₁ ix₂ c) := by
  let _ := D.instAG; let _ := D.instModA
  have hL : ∀ (c : Fin (k₁ + k₂)) (hc : c.1 < k₁),
      ix₁ ⟨c.1, hc⟩ = Fin.addCases ix₁ ix₂ c := fun c hc =>
    (Fin.addCases_left (⟨c.1, hc⟩ : Fin k₁)).symm.trans
      (congrArg (Fin.addCases ix₁ ix₂) (Fin.ext rfl))
  have hR : ∀ (c : Fin (k₁ + k₂)) (hc : ¬ c.1 < k₁),
      ix₂ ⟨c.1 - k₁, by omega⟩ = Fin.addCases ix₁ ix₂ c := fun c hc =>
    (Fin.addCases_right (⟨c.1 - k₁, by omega⟩ : Fin k₂)).symm.trans
      (congrArg (Fin.addCases ix₁ ix₂) (Fin.ext (by dsimp; omega)))
  have hadd : ∀ {x y} (p : x = y) (a b : D.obj x),
      D.castD p (a + b) = D.castD p a + D.castD p b := by rintro _ _ rfl _ _; rfl
  have hsmul : ∀ {x y} (p : x = y) (r : A) (a : D.obj x),
      D.castD p (r • a) = r • D.castD p a := by rintro _ _ rfl _ _; rfl
  have hinv : ∀ {x y} (p : x = y) (q : y = x) (a : D.obj x),
      D.castD q (D.castD p a) = a := by intro _ _ p _ _; subst p; rfl
  exact
    { toFun := fun p c =>
        if hc : c.1 < k₁ then D.castD (hL c hc) (p.1 ⟨c.1, hc⟩)
        else D.castD (hR c hc) (p.2 ⟨c.1 - k₁, by omega⟩)
      invFun := fun f =>
        (fun a => D.castD (Fin.addCases_left a) (f (Fin.castAdd k₂ a)),
         fun b => D.castD (Fin.addCases_right b) (f (Fin.natAdd k₁ b)))
      left_inv := fun p => Prod.ext
        (funext fun a => (congrArg (D.castD (Fin.addCases_left a)) (dif_pos a.2)).trans
          (hinv _ _ _))
        (funext fun b => by
          have hnn : ¬ (Fin.natAdd k₁ b).1 < k₁ := by dsimp; omega
          refine (congrArg (D.castD (Fin.addCases_right b)) (dif_neg hnn)).trans ?_
          exact (show ∀ (b' : Fin k₂) (_ : b' = b) q1 q2,
              D.castD q2 (D.castD q1 (p.2 b')) = p.2 b from
            by rintro _ rfl q1 q2; exact hinv q1 q2 _) _ (Fin.ext (by dsimp; omega)) _ _)
      right_inv := fun f => funext fun c => by
        dsimp only; by_cases hc : c.1 < k₁
        · rw [dif_pos hc]; exact hinv _ _ _
        · rw [dif_neg hc]
          exact (show ∀ (c' : Fin (k₁ + k₂)) (_ : c' = c) q1 q2,
              D.castD q2 (D.castD q1 (f c')) = f c from
            by rintro _ rfl q1 q2; exact hinv q1 q2 _) _ (Fin.ext (by dsimp; omega)) _ _
      map_add' := fun p q => funext fun c => by
        let fn (z : (∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) :
            D.obj (Fin.addCases ix₁ ix₂ c) :=
          if hc : c.1 < k₁ then D.castD (hL c hc) (z.1 ⟨c.1, hc⟩)
          else D.castD (hR c hc) (z.2 ⟨c.1 - k₁, by omega⟩)
        change fn (p + q) = fn p + fn q; dsimp only [fn]
        by_cases hc : c.1 < k₁
        · rw [dif_pos hc, dif_pos hc, dif_pos hc]; exact hadd _ (p.1 _) (q.1 _)
        · rw [dif_neg hc, dif_neg hc, dif_neg hc]; exact hadd _ (p.2 _) (q.2 _)
      map_smul' := fun r p => funext fun c => by
        let fn (z : (∀ a, D.obj (ix₁ a)) × (∀ b, D.obj (ix₂ b))) :
            D.obj (Fin.addCases ix₁ ix₂ c) :=
          if hc : c.1 < k₁ then D.castD (hL c hc) (z.1 ⟨c.1, hc⟩)
          else D.castD (hR c hc) (z.2 ⟨c.1 - k₁, by omega⟩)
        change fn (r • p) = r • fn p; dsimp only [fn]
        by_cases hc : c.1 < k₁
        · rw [dif_pos hc, dif_pos hc]; exact hsmul _ r (p.1 _)
        · rw [dif_neg hc, dif_neg hc]; exact hsmul _ r (p.2 _) }

private lemma MeshTubeData.packProp {K A : Type u} [Field K] [Ring A] [Algebra K A] {e h : ℕ}
    (D : MeshTubeData K A e h) (P : Prop) (z : P → Fin e ⊕ (Fin e × Fin h)) :
    let _ := D.instAG; let _ := D.instModA
    ∃ (k : ℕ) (ix : Fin k → Fin e ⊕ (Fin e × Fin h)),
      Subsingleton (Fin k) ∧ (∀ a, ∃ hp : P, ix a = z hp) ∧
      Nonempty ((∀ hp : PLift P, D.obj (z hp.1)) ≃ₗ[A] ∀ a : Fin k, D.obj (ix a)) := by
  classical
  let _ := D.instAG; let _ := D.instModA
  by_cases hp : P
  · exact ⟨1, fun _ => z hp, inferInstance, fun _ => ⟨hp, rfl⟩,
      ⟨{ toFun := fun f _ => f ⟨hp⟩, invFun := fun g _ => g 0,
         left_inv := fun _ => rfl,
         right_inv := fun g => funext fun a => congrArg g (Subsingleton.elim 0 a),
         map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩⟩
  · exact ⟨0, Fin.elim0, inferInstance, fun a => Fin.elim0 a,
      ⟨{ toFun := fun _ a => Fin.elim0 a, invFun := fun _ h' => absurd h'.1 hp,
         left_inv := fun _ => funext fun h' => absurd h'.1 hp,
         right_inv := fun _ => funext fun a => Fin.elim0 a,
         map_add' := fun _ _ => funext fun a => Fin.elim0 a,
         map_smul' := fun _ _ => funext fun a => Fin.elim0 a }⟩⟩

private lemma MeshTubeData.mkRect11 {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (_hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hb2 : 1 ≤ l.1 + 1),
      D.RectOK i l 1 1 le_rfl ha2 le_rfl hb2 := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  let RMod (i : Fin e) (l : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (l.1 + a < h), D.obj (Sum.inr (i, ⟨l.1 + a, hR.1⟩))
  let LMod (i : Fin e) (l : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ l.1), D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩))
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let RectOK := D.RectOK
  have hfL1 : ∀ (j : Fin e) (r : Fin h) (hr : 0 < r.1) (z : D.obj (Sum.inr (j, r))),
      D.fL_it j r 1 hr z = D.fL j r hr z := fun j r hr z => by
    have hdef : D.fL_it j r 1 hr z =
        castInr (u := (sh (sh j 0) 1, ⟨r.1 - 1, by have := r.2; omega⟩))
          (v := (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩))
          (Prod.ext (congrArg (fun x => sh x 1) (hsh0 j)) rfl)
          (D.fL (sh j 0) r hr (castInr (u := (j, r)) (v := (sh j 0, r))
            (Prod.ext (hsh0 j).symm rfl) z)) := rfl
    rw [hdef]
    exact (show ∀ (j' : Fin e) (_ : j' = j) (q1 : (j, r) = (j', r))
        (q2 : (sh j' 1, (⟨r.1 - 1, by have := r.2; omega⟩ : Fin h)) =
          (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩)),
        castInr q2 (D.fL j' r hr (castInr q1 z)) = D.fL j r hr z from by
      rintro _ rfl q1 q2; cases q1; cases q2; rfl) (sh j 0) (hsh0 j) _ _
  have hfR1_L : ∀ (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hL : 1 ≤ l.1)
      (w : D.obj (Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))),
      castInr (u := (sh i 1, ⟨l.1 - 1 + 1, by omega⟩)) (v := (sh i 1, ⟨l.1 + 1 - 1, by omega⟩))
        (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        (D.fR_it (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ 1 (by dsimp; omega) w) =
      D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w :=
    fun i l ha2 hL w =>
      (show ∀ (l' : Fin h) (_ : l' = l) (q : (sh i 1, l') = (sh i 1, l)) (p : l'.1 = l.1 - 1 + 1),
          castInr q (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l' p w) =
            D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w from by
        rintro _ rfl q _; cases q; rfl)
        ⟨l.1 - 1 + 1, by omega⟩ (Fin.ext (by dsimp; omega)) _ rfl
  have h11 : ∀ (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hb2 : 1 ≤ l.1 + 1),
      RectOK i l 1 1 le_rfl ha2 le_rfl hb2 := fun i l ha2 hb2 => by
    have hL_term : ∀ (z : LMod i l 1),
        (if hL : 1 ≤ l.1 then
          D.castInr (u := (sh i 1, ⟨l.1 - 1 + 1, by omega⟩))
            (v := (sh i 1, ⟨l.1 + 1 - 1, by omega⟩))
            (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
            (D.fR_it (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ 1 (by dsimp; omega) (z ⟨hL⟩))
        else 0) =
        (if hL : 0 < l.1 then
          D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) (z ⟨hL⟩)
        else 0) := fun z => by
      by_cases hL : 1 ≤ l.1
      · rw [dif_pos hL, dif_pos (show 0 < l.1 from hL)]; exact hfR1_L i l ha2 hL (z ⟨hL⟩)
      · rw [dif_neg hL, dif_neg (show ¬ 0 < l.1 from hL)]
    have hL_sgn : ∀ (z : LMod i l 1),
        ((if hL : 1 ≤ l.1 then
          ((if D.meshNeg (i, l) then -LinearMap.id else LinearMap.id) :
            D.obj (Sum.inr (sh i 1, l)) →ₗ[A]
              D.obj (Sum.inr (sh i 1, l))).comp
            ((D.castInr (u := (sh i 1, ⟨l.1 - 1 + 1, by omega⟩))
              (v := (sh i 1, ⟨l.1 + 1 - 1, by omega⟩))
              (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
              ((D.fR_it (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ 1 (by dsimp; omega)).comp
                (LinearMap.proj (PLift.up hL))))
        else (0 : LMod i l 1 →ₗ[A] D.obj (Sum.inr (sh i 1, l)))) z) =
        (if hL : 0 < l.1 then
          let w := D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) (z ⟨hL⟩)
          if D.meshNeg (i, l) then -w else w
        else 0) := fun z => by
      by_cases hL : 1 ≤ l.1
      · rw [dif_pos hL, dif_pos (show 0 < l.1 from hL)]
        dsimp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
        refine (congrArg (fun w => (if D.meshNeg (i, l) then -LinearMap.id else LinearMap.id) w)
          (hfR1_L i l ha2 hL (z ⟨hL⟩))).trans ?_
        cases D.meshNeg (i, l) <;> rfl
      · rw [dif_neg hL, dif_neg (show ¬ 0 < l.1 from hL)]; rfl
    have hR_term : ∀ (r : RMod i l 1),
        ((if hR : l.1 + 1 < h then
          ((if false then -LinearMap.id else LinearMap.id) :
            D.obj (Sum.inr (sh i 1, l)) →ₗ[A] D.obj (Sum.inr (sh i 1, l))).comp
            ((D.fL_it i ⟨l.1 + 1, hR⟩ 1 (Nat.succ_pos l.1)).comp
              (LinearMap.proj (PLift.up hR)))
        else (0 : RMod i l 1 →ₗ[A] D.obj (Sum.inr (sh i 1, l)))) r) =
        (if hR : l.1 + 1 < h then
          D.fL i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (r ⟨hR⟩)
        else (0 : D.obj (Sum.inr (sh i 1, l)))) := fun r => by
      by_cases hR : l.1 + 1 < h
      · rw [dif_pos hR, dif_pos hR]; exact hfL1 i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (r ⟨hR⟩)
      · rw [dif_neg hR, dif_neg hR]; rfl
    by_cases hs : (D.pMid (i, l)).isSome
    · rcases Option.isSome_iff_exists.mp hs with ⟨j₀, hpm⟩
      refine ⟨1, fun _ => j₀, false, D.meshNeg (i, l),
        { toFun := fun u _ => D.fP (i, l) j₀ hpm u
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ },
        -(D.gP (i, l) j₀ hpm).comp (LinearMap.proj 0),
        fun c => ?_, fun u => ?_, fun r z p h0 => ?_, fun y _ g hnb => ?_⟩
      · rcases D.mesh_surj i l c with ⟨yR, yL, yP, hy⟩
        refine ⟨fun hR => yR hR.1, fun hL => yL hL.1, fun _ => yP j₀ hpm, ?_⟩
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => D.gP (i, l) j hp (yP j hp)) =
            ((fun j hp => D.gP (i, l) j hp (yP j hp)) j₀ hpm) :=
          (by
              split
              · next hp_ => cases (hpm).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((hpm).symm.trans hp_); rfl)
        rw [hm] at hy; rw [← hy, sub_eq_add_neg]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · by_cases hR : l.1 + 1 < h
          · rw [dif_pos hR, dif_pos hR]; exact hfL1 i ⟨l.1 + 1, hR⟩ (Nat.succ_pos l.1) (yR hR)
          · rw [dif_neg hR, dif_neg hR]; rfl
        · by_cases hL : 1 ≤ l.1
          · rw [dif_pos hL, dif_pos (show 0 < l.1 from hL)]
            dsimp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
            rw [hfR1_L i l ha2 hL (yL hL)]; cases D.meshNeg (i, l) <;> rfl
          · rw [dif_neg hL, dif_neg (show ¬ 0 < l.1 from hL)]; rfl
      · have hc := D.mesh_comp i l u
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => D.gP (i, l) j hp (D.fP (i, l) j hp u)) =
            ((fun j hp => D.gP (i, l) j hp (D.fP (i, l) j hp u)) j₀ hpm) :=
          (by
              split
              · next hp_ => cases (hpm).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((hpm).symm.trans hp_); rfl)
        rw [hm] at hc; rw [← hc, sub_eq_add_neg]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · exact hR_term fun hR => D.fR i l ⟨l.1 + 1, hR.1⟩ rfl u
        · refine (hL_sgn fun hL => D.fL_it i l 1 hL.1 u).trans ?_
          by_cases hL : 0 < l.1
          · rw [dif_pos hL, dif_pos hL]; dsimp only; rw [hfL1 i l hL u]
          · rw [dif_neg hL, dif_neg hL]
      · let yP : ∀ j, D.pMid (i, l) = some j → D.obj (Sum.inl j) := fun j hp' =>
          D.castD (congrArg Sum.inl (Option.some.inj (hpm.symm.trans hp'))) (p 0)
        rcases D.mesh_exact i l (fun hR => r ⟨hR⟩) (fun hL => z ⟨hL⟩) yP (by
          have hm : (match hp : D.pMid (i, l) with
              | none => (0 : _) | some j => D.gP (i, l) j hp (yP j hp)) =
              ((fun j hp => D.gP (i, l) j hp (yP j hp)) j₀ hpm) :=
            (by
              split
              · next hp_ => cases (hpm).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((hpm).symm.trans hp_); rfl)
          rw [hm, ← hR_term r, ← hL_sgn z, sub_eq_add_neg]
          exact h0)
          with ⟨u, huR, huL, huP⟩
        exact ⟨u, funext fun ⟨hR⟩ => huR hR,
          funext fun ⟨hL⟩ => (hfL1 i l hL u).trans (huL hL),
          funext fun t => Subsingleton.elim t 0 ▸ huP j₀ hpm⟩
      · rcases D.mesh_left i l y g hnb with ⟨αR, αL, αP, hα⟩
        refine ⟨if hR : l.1 + 1 < h then (αR hR).comp (LinearMap.proj ⟨hR⟩) else 0,
          if hL : 1 ≤ l.1 then (αL hL).comp (LinearMap.proj ⟨hL⟩) else 0,
          (αP j₀ hpm).comp (LinearMap.proj 0), fun u => ?_⟩
        have ha := hα u
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => αP j hp (D.fP (i, l) j hp u)) =
            ((fun j hp => αP j hp (D.fP (i, l) j hp u)) j₀ hpm) :=
          (by
              split
              · next hp_ => cases (hpm).symm.trans hp_
              · next _ hp_ => cases Option.some.inj ((hpm).symm.trans hp_); rfl)
        rw [hm] at ha; rw [← ha]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · split_ifs with hR <;> rfl
        · by_cases hL : 1 ≤ l.1
          · rw [dif_pos hL, dif_pos (show 0 < l.1 from hL)]
            exact congrArg (αL hL) (hfL1 i l hL u)
          · rw [dif_neg hL, dif_neg (show ¬ 0 < l.1 from hL)]; rfl
    · have hpm : D.pMid (i, l) = none := Option.not_isSome_iff_eq_none.mp hs
      refine ⟨0, Fin.elim0, false, D.meshNeg (i, l), 0, 0,
        fun c => ?_, fun u => ?_, fun r z p h0 => ?_, fun y _ g hnb => ?_⟩
      · rcases D.mesh_surj i l c with ⟨yR, yL, yP, hy⟩
        refine ⟨fun hR => yR hR.1, fun hL => yL hL.1, 0, ?_⟩
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => D.gP (i, l) j hp (yP j hp)) = 0 :=
          (by
              split
              · rfl
              · next _ hp_ => cases (hpm).symm.trans hp_)
        rw [hm, sub_zero] at hy; rw [← hy, LinearMap.zero_apply, add_zero]
        exact congrArg₂ (· + ·) (hR_term fun hR => yR hR.1) (hL_sgn fun hL => yL hL.1)
      · have hc := D.mesh_comp i l u
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => D.gP (i, l) j hp (D.fP (i, l) j hp u)) = 0 :=
          (by
              split
              · rfl
              · next _ hp_ => cases (hpm).symm.trans hp_)
        rw [hm, sub_zero] at hc; rw [← hc, LinearMap.zero_apply, add_zero]
        refine congrArg₂ (· + ·) (hR_term fun hR => D.fR i l ⟨l.1 + 1, hR.1⟩ rfl u) ?_
        refine (hL_sgn fun hL => D.fL_it i l 1 hL.1 u).trans ?_
        by_cases hL : 0 < l.1
        · rw [dif_pos hL, dif_pos hL]; dsimp only; rw [hfL1 i l hL u]
        · rw [dif_neg hL, dif_neg hL]
      · rcases D.mesh_exact i l (fun hR => r ⟨hR⟩) (fun hL => z ⟨hL⟩)
          (fun _ h' => by cases hpm.symm.trans h') (by
            have hm : (match hp : D.pMid (i, l) with
                | none => (0 : _) | some j => D.gP (i, l) j hp (by cases hpm.symm.trans hp)) = 0 :=
              (by
              split
              · rfl
              · next _ hp_ => cases (hpm).symm.trans hp_)
            rw [hm, sub_zero]
            rw [LinearMap.zero_apply, add_zero] at h0
            rw [← hR_term r, ← hL_sgn z]; exact h0)
          with ⟨u, huR, huL, _⟩
        exact ⟨u, funext fun ⟨hR⟩ => huR hR,
          funext fun ⟨hL⟩ => (hfL1 i l hL u).trans (huL hL), funext fun t => Fin.elim0 t⟩
      · rcases D.mesh_left i l y g hnb with ⟨αR, αL, αP, hα⟩
        refine ⟨if hR : l.1 + 1 < h then (αR hR).comp (LinearMap.proj ⟨hR⟩) else 0,
          if hL : 1 ≤ l.1 then (αL hL).comp (LinearMap.proj ⟨hL⟩) else 0, 0, fun u => ?_⟩
        have ha := hα u
        have hm : (match hp : D.pMid (i, l) with
            | none => (0 : _) | some j => αP j hp (D.fP (i, l) j hp u)) = 0 :=
          (by
              split
              · rfl
              · next _ hp_ => cases (hpm).symm.trans hp_)
        rw [hm, add_zero] at ha; rw [← ha, LinearMap.zero_apply, add_zero]
        refine congrArg₂ (· + ·) (by split_ifs with hR <;> rfl) ?_
        by_cases hL : 1 ≤ l.1
        · rw [dif_pos hL, dif_pos (show 0 < l.1 from hL)]
          exact congrArg (αL hL) (hfL1 i l hL u)
        · rw [dif_neg hL, dif_neg (show ¬ 0 < l.1 from hL)]; rfl
  exact h11

private lemma MeshTubeData.mkRect1b {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (b : ℕ) (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hb1 : 1 ≤ b)
      (hb2 : b ≤ l.1 + 1), D.RectOK i l 1 b le_rfl ha2 hb1 hb2 := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, hnot_bij_comp_mid, hmesh_not_split⟩
  -- Helper packaging an optional `R`, optional `L`, and finite list of projectives `ps` into `Fin
  -- m`.
  let joinPi {k₁ k₂ : ℕ} := D.joinPi (k₁ := k₁) (k₂ := k₂)
  have packProp := D.packProp
  let fR_it := D.fR_it
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  have hfR_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : l.1 + d < h), 1 ≤ d →
      ¬ Function.Bijective (fR_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    exact hnot_bij_comp_mid (D.fR i ⟨l.1 + d', by omega⟩ ⟨l.1 + (d' + 1), hd⟩
      (by dsimp; omega)) (fR_it i l d' (by omega))
      (Or.inl (hnot_bij_ne (fun he => by
        have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
        _))
  have hfL_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : d ≤ l.1), 1 ≤ d →
      ¬ Function.Bijective (fL_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    intro hbij
    have hpt : (sh (sh i d') 1, (⟨l.1 - d' - 1, by have := l.2; omega⟩ : Fin h)) =
        (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩) :=
      Prod.ext (hsh_add i d' 1) (Fin.ext (by dsimp; omega))
    let eqE : D.obj (Sum.inr (sh (sh i d') 1, ⟨l.1 - d' - 1, by have := l.2; omega⟩)) ≃ₗ[A]
        D.obj (Sum.inr (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩)) :=
      castInr hpt
    have hb2 : Function.Bijective
        ((D.fL (sh i d') ⟨l.1 - d', by have := l.2; omega⟩ (by dsimp; omega)).comp
          (fL_it i l d' (by omega))) :=
      ⟨fun a b hab => hbij.1 (show eqE _ = eqE _ from congrArg eqE hab),
       fun z => let ⟨a, ha⟩ := hbij.2 (eqE z); ⟨a, eqE.injective ha⟩⟩
    exact hnot_bij_comp_mid _ _ (Or.inl (hnot_bij_ne (fun he => by
      have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
      _)) hb2
  have hfL_add : ∀ (i : Fin e) (l : Fin h) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ l.1),
      fL_it i l (d₁ + d₂) hd =
        (castInr (Prod.ext (hsh_add i d₁ d₂) (Fin.ext (by dsimp; omega)))).toLinearMap.comp
          ((fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp only; omega)).comp
            (fL_it i l d₁ (by omega))) := by
    intro i l d₁ d₂; induction d₂ with
    | zero =>
      intro hd; apply LinearMap.ext; intro x
      change fL_it i l d₁ hd x =
        castInr _ (castInr _ (fL_it i l d₁ (by omega) x))
      have hcast : ∀ {u v w : Fin e × Fin h} (h1 : u = v) (h2 : v = w) (z : D.obj (Sum.inr u)),
          castInr h2 (castInr h1 z) = castInr (h1.trans h2) z := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hcast]; rfl
    | succ d₂ ih =>
      intro hd; apply LinearMap.ext; intro x
      have hih := LinearMap.congr_fun (ih (by omega)) x
      change castInr _ (D.fL (sh i (d₁ + d₂)) ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (by dsimp; omega) (fL_it i l (d₁ + d₂) (by omega) x)) =
        castInr _ (castInr _ (D.fL (sh (sh i d₁) d₂)
          ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ (by dsimp; omega)
          (fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
            (fL_it i l d₁ (by omega) x))))
      rw [hih]; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
        (fL_it i l d₁ (by omega) x) = y
      have aux : ∀ (j₁ j₂ : Fin e) (hj : j₁ = j₂) (k₁ k₂ : Fin h) (hk : k₁ = k₂)
          (h1 : 0 < k₁.1) (h2 : 0 < k₂.1) (u : Fin e × Fin h)
          (p1 : (sh j₂ 1, (⟨k₂.1 - 1, by have := k₂.2; omega⟩ : Fin h)) = u)
          (p2 : (sh j₁ 1, (⟨k₁.1 - 1, by have := k₁.2; omega⟩ : Fin h)) =
            (sh (sh i d₁) (d₂ + 1), ⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩))
          (p3 : (sh (sh i d₁) (d₂ + 1),
            (⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩ : Fin h)) = u)
          (z : D.obj (Sum.inr (j₁, k₁))),
          castInr p1 (D.fL j₂ k₂ h2 (castInr (Prod.ext hj hk) z)) =
            castInr p3 (castInr p2 (D.fL j₁ k₁ h1 z)) := by
        rintro j _ rfl k _ rfl h1 _ _ rfl p2 p3 z
        have : ∀ {a b : Fin e × Fin h} (q1 : a = b) (q2 : b = a) (w : D.obj (Sum.inr a)),
            castInr q2 (castInr q1 w) = w := by intro _ _ q1 q2 _; cases q1; rfl
        exact (this p2 p3 _).symm
      exact aux (sh (sh i d₁) d₂) (sh i (d₁ + d₂)) (hsh_add i d₁ d₂)
        ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (Fin.ext (Nat.sub_sub l.1 d₁ d₂)) _ _ _ _ _ _ y
  -- Two-step induction building `A × B` rectangular exact sequences (`1 ≤ a ≤ h - l`, `1 ≤ b ≤
  -- l+1`)
  -- via `exactSeq_splice`, carrying exact projective direct sums `∀ t : Fin k, D.obj (Sum.inl _)`.
  let RMod (i : Fin e) (l : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (l.1 + a < h), D.obj (Sum.inr (i, ⟨l.1 + a, hR.1⟩))
  let LMod (i : Fin e) (l : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ l.1), D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩))
  let rInt (i : Fin e) (l : Fin h) (a b : ℕ) (y : Fin e ⊕ (Fin e × Fin h)) : Prop :=
    ∀ a' < a, ∀ b' < b, (a' ≠ 0 ∨ b' ≠ 0) → b' ≤ l.1 + a' →
      ∀ hlt : l.1 + a' - b' < h, y ≠ Sum.inr (sh i b', ⟨l.1 + a' - b', hlt⟩)
  let RectOK := D.RectOK
  have hfL1 : ∀ (j : Fin e) (r : Fin h) (hr : 1 ≤ r.1) z,
      fL_it j r 1 hr z = D.fL j r hr z := fun j r hr z => by
    have hdef : fL_it j r 1 hr z =
        castInr (u := (sh (sh j 0) 1, ⟨r.1 - 0 - 1, by have := r.2; omega⟩))
          (v := (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩)) (Prod.ext (hsh_add j 0 1) rfl)
          (D.fL (sh j 0) ⟨r.1 - 0, r.2⟩ hr
            (castInr (u := (j, r)) (v := (sh j 0, ⟨r.1 - 0, r.2⟩))
              (Prod.ext (hsh0 j).symm rfl) z)) := rfl
    rw [hdef]
    exact (show ∀ (j' : Fin e) (_ : j' = j) (q1 : (j, r) = (j', r))
        (q2 : (sh j' 1, (⟨r.1 - 1, by have := r.2; omega⟩ : Fin h)) =
          (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩)),
        castInr q2 (D.fL j' r hr (castInr q1 z)) = D.fL j r hr z from by
      rintro _ rfl q1 q2; cases q1; cases q2; rfl) (sh j 0) (hsh0 j) _ _
  have hfR1_L : ∀ (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hL : 1 ≤ l.1)
      (w : D.obj (Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))),
      castInr (u := (sh i 1, ⟨l.1 - 1 + 1, by omega⟩)) (v := (sh i 1, ⟨l.1 + 1 - 1, by omega⟩))
        (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        (D.fR_it (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ 1 (by dsimp; omega) w) =
      D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w :=
    fun i l ha2 hL w =>
      (show ∀ (l' : Fin h) (_ : l' = l) (q : (sh i 1, l') = (sh i 1, l)) (p : l'.1 = l.1 - 1 + 1),
          castInr q (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l' p w) =
            D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w from by
        rintro _ rfl q _; cases q; rfl)
        ⟨l.1 - 1 + 1, by omega⟩ (Fin.ext (by dsimp; omega)) _ rfl
  have h11 := D.mkRect11 hinj
  have hcol : ∀ (b : ℕ) (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h)
      (hb1 : 1 ≤ b) (hb2 : b ≤ l.1 + 1), RectOK i l 1 b le_rfl ha2 hb1 hb2 := by
    intro b; induction b with
    | zero => intro _ _ _ hb1; omega
    | succ b ihb =>
      intro i l ha2 hb1 hb2
      rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hbpos
      · exact h11 i l ha2 hb2
      · -- Inductive column step `1 × b` + `1 × 1` → `1 × (b + 1)` via `exactSeq_splice`.
        have hb_le : b ≤ l.1 := by omega
        rcases ihb i l ha2 hbpos (by omega) with
          ⟨k₁, pm₁, nR₁, nL₁, ιP₁, πP₁, hs₁, hc₁, hx₁, hl₁⟩
        let lb : Fin h := ⟨l.1 - b, by have := l.2; omega⟩
        rcases h11 (sh i b) lb (by have := l.2; dsimp [lb]; omega)
          (Nat.succ_le_succ (Nat.zero_le _)) with
          ⟨k₂, pm₂, nR₂, nL₂, ιP₂, πP₂, hs₂, hc₂, hx₂, hl₂⟩
        -- Evaluate `Z = W(sh i b, lb)`, `C₀ = W(sh i b, l + 1 - b)`, `C' = W(sh i (b+1), l - b)`.
        have hlt_lb : lb.1 + 1 < h := by dsimp [lb]; omega
        have heC₀ : (sh i b, (⟨lb.1 + 1, hlt_lb⟩ : Fin h)) =
            (sh i b, ⟨l.1 + 1 - b, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp [lb]; omega))
        let eC₀ : D.obj (Sum.inr (sh i b, ⟨lb.1 + 1, hlt_lb⟩)) ≃ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩)) := castInr heC₀
        have heC' : (sh (sh i b) 1, (⟨lb.1 + 1 - 1, by dsimp [lb]; omega⟩ : Fin h)) =
            (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩) :=
          Prod.ext (hsh_add i b 1) (Fin.ext (by dsimp [lb]; omega))
        let eC' : D.obj (Sum.inr (sh (sh i b) 1, ⟨lb.1 + 1 - 1, by dsimp [lb]; omega⟩)) ≃ₗ[A]
            D.obj (Sum.inr (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩)) := castInr heC'
        have hcastInr_inv : ∀ {u v : Fin e × Fin h} (p : u = v) (q : v = u)
            (z : D.obj (Sum.inr u)), castInr q (castInr p z) = z := by
          intro _ _ p _ _; cases p; rfl
        let eL' : LMod (sh i b) lb 1 ≃ₗ[A] LMod i l (b + 1) :=
          { toFun := fun f hL =>
              have h1 : 1 ≤ lb.1 := by have := hL.1; dsimp [lb]; omega
              castInr (u := (sh (sh i b) 1, ⟨lb.1 - 1, by have := lb.2; omega⟩))
                (v := (sh i (b + 1), ⟨l.1 - (b + 1), by have := l.2; omega⟩))
                (Prod.ext (hsh_add i b 1) (Fin.ext (by dsimp [lb]; omega))) (f ⟨h1⟩)
            invFun := fun g hL =>
              have h1 : b + 1 ≤ l.1 := by have := hL.1; dsimp [lb] at this; omega
              castInr (u := (sh i (b + 1), ⟨l.1 - (b + 1), by have := l.2; omega⟩))
                (v := (sh (sh i b) 1, ⟨lb.1 - 1, by have := lb.2; omega⟩))
                (Prod.ext (hsh_add i b 1).symm (Fin.ext (by dsimp [lb]; omega))) (g ⟨h1⟩)
            left_inv := fun _ => funext fun ⟨_⟩ => hcastInr_inv _ _ _
            right_inv := fun _ => funext fun ⟨_⟩ => hcastInr_inv _ _ _
            map_add' := fun a₁ a₂ => funext fun _ => (castInr _).map_add (a₁ _) (a₂ _)
            map_smul' := fun c₁ a₁ => funext fun _ => (castInr _).map_smul c₁ (a₁ _) }
        let j₁ : D.obj (Sum.inr (sh i b, lb)) →ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩)) :=
          eC₀.toLinearMap.comp (fR_it (sh i b) lb 1 hlt_lb)
        let jL : D.obj (Sum.inr (sh i b, lb)) →ₗ[A] LMod i l (b + 1) :=
          eL'.toLinearMap.comp
            ({ toFun := fun z hL => fL_it (sh i b) lb 1 hL.1 z
               map_add' := fun z₁ z₂ => funext fun hL => (fL_it (sh i b) lb 1 hL.1).map_add z₁ z₂
               map_smul' := fun r z => funext fun hL =>
                 (fL_it (sh i b) lb 1 hL.1).map_smul r z } :
              D.obj (Sum.inr (sh i b, lb)) →ₗ[A] LMod (sh i b) lb 1)
        let q₁ : D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩)) →ₗ[A]
            D.obj (Sum.inr (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩)) :=
          eC'.toLinearMap.comp ((sgn nR₂).comp
            ((fL_it (sh i b) ⟨lb.1 + 1, hlt_lb⟩ 1 (by dsimp [lb]; omega)).comp
              eC₀.symm.toLinearMap))
        let qL : LMod i l (b + 1) →ₗ[A]
            D.obj (Sum.inr (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩)) :=
          if hL : b + 1 ≤ l.1 then
            (sgn nL₂).comp ((castInr (u := (sh i (b + 1), ⟨l.1 - (b + 1) + 1, by omega⟩))
              (v := (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩))
              (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
              ((fR_it (sh i (b + 1)) ⟨l.1 - (b + 1), by have := l.2; omega⟩ 1
                (by dsimp; omega)).comp (LinearMap.proj ⟨hL⟩)))
          else 0
        have hqL_eq : ∀ z' : LMod (sh i b) lb 1,
            qL (eL' z') = eC' ((if hL : 1 ≤ lb.1 then
              (sgn nL₂).comp ((castInr
                (u := (sh (sh i b) 1, ⟨lb.1 - 1 + 1, by dsimp [lb]; omega⟩))
                (v := (sh (sh i b) 1, ⟨lb.1 + 1 - 1, by dsimp [lb]; omega⟩))
                (Prod.ext rfl (Fin.ext (by
                  change lb.1 - 1 + 1 = lb.1 + 1 - 1
                  have : 1 ≤ lb.1 := hL; omega)))).toLinearMap.comp
                ((fR_it (sh (sh i b) 1) ⟨lb.1 - 1, by omega⟩ 1 (by dsimp [lb]; omega)).comp
                  (LinearMap.proj (PLift.up hL)))) else 0) z') := fun z' => by
          by_cases hL : b + 1 ≤ l.1
          · have hL' : 1 ≤ lb.1 := by dsimp [lb]; omega
            dsimp only [qL, eL', eC']; rw [dif_pos hL, dif_pos hL']
            dsimp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, fR_it, MeshTubeData.fR_it]
            have hsn : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
                (eq : X ≃ₗ[A] Y) (nb : Bool) (x : X), eq (sgn nb x) = sgn nb (eq x) :=
              fun eq nb x => by cases nb <;> simp [sgn]
            rw [hsn]; congr 1
            exact (show ∀ (i1 i2 : Fin e) (_ : i1 = i2) (u1 u2 v1 v2 c1 c2 : Fin h)
                (_ : u1 = u2) (_ : v1 = v2) (_ : c1 = c2)
                (p1 : v1.1 = u1.1 + 1) (p2 : v2.1 = u2.1 + 1)
                (q1 : (i2, v2) = (i2, c2)) (q2 : (i1, v1) = (i1, c1))
                (q3 : (i1, u1) = (i2, u2)) (q4 : (i1, c1) = (i2, c2))
                (w : D.obj (Sum.inr (i1, u1))),
                castInr q1 (D.fR i2 u2 v2 p2 (castInr q3 w)) =
                  castInr q4 (castInr q2 (D.fR i1 u1 v1 p1 w)) from by
              rintro _ _ rfl _ _ _ _ _ _ rfl rfl rfl _ _ q1 q2 q3 q4 _
              cases q1; cases q2; cases q3; cases q4; rfl)
              (sh (sh i b) 1) (sh i (b + 1)) (hsh_add i b 1)
              ⟨lb.1 - 1, _⟩ ⟨l.1 - (b + 1), _⟩ ⟨lb.1 - 1 + 1, _⟩ ⟨l.1 - (b + 1) + 1, _⟩
              ⟨lb.1 + 1 - 1, _⟩ ⟨l.1 + 1 - (b + 1), _⟩
              (Fin.ext (by dsimp [lb]; omega)) (Fin.ext (by dsimp [lb]; omega))
              (Fin.ext (by dsimp [lb]; omega)) _ _ _ _ _ _ (z' ⟨hL'⟩)
          · have hL' : ¬ 1 ≤ lb.1 := by dsimp [lb]; omega
            dsimp only [qL]; rw [dif_neg hL, dif_neg hL']; simp
        let πR₁ : RMod i l 1 →ₗ[A] D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩)) :=
          if hR : l.1 + 1 < h then
            (sgn nR₁).comp ((fL_it i ⟨l.1 + 1, hR⟩ b (by dsimp only; omega)).comp
              (LinearMap.proj ⟨hR⟩))
          else 0
        have hsp := exactSeq_splice nL₁
          (ιR := { toFun := fun u (hR : PLift (l.1 + 1 < h)) => fR_it i l 1 hR.1 u
                   map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                   map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ })
          (ιZ := fL_it i l b hb_le) (ιP := ιP₁) (πR := πR₁) (πP := πP₁)
          (j₁ := j₁) (jL := jL) (jP := ιP₂) (q₁ := q₁) (qL := qL)
          (qP := eC'.toLinearMap.comp πP₂)
          (fun c => by
            rcases hs₁ c with ⟨r, z, p, h⟩
            refine ⟨r, z ⟨hb_le⟩, p, ?_⟩; rw [← h]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
            rw [dif_pos hb_le]
            cases nL₁ <;> (dsimp only [j₁, eC₀, sgn, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]; rfl))
          (fun u => by
            rw [← hc₁ u]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
            rw [dif_pos hb_le]
            cases nL₁ <;> (dsimp only [j₁, eC₀, sgn, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
              LinearMap.coe_mk, AddHom.coe_mk]; rfl))
          (fun r z p h0 => by
            rcases hx₁ r (fun _ => z) p (by
              rw [← h0]
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
              rw [dif_pos hb_le]
              cases nL₁ <;> (dsimp only [j₁, eC₀, sgn, LinearMap.comp_apply,
                LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]; rfl)) with ⟨u, h1, h2, h3⟩
            exact ⟨u, h1, congrFun h2 ⟨hb_le⟩, h3⟩)
          (fun c' => by
            rcases hs₂ (eC'.symm c') with ⟨w, l', p', h⟩
            refine ⟨eC₀ (w ⟨hlt_lb⟩), eL' l', p', ?_⟩
            rw [hqL_eq]; have h1 := congrArg eC' h
            rw [map_add, map_add, eC'.apply_symm_apply] at h1; rw [← h1]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
            rw [dif_pos hlt_lb]
            dsimp only [q₁, LinearMap.comp_apply, LinearMap.proj_apply,
              LinearEquiv.coe_toLinearMap]
            rw [eC₀.symm_apply_apply])
          (fun z => by
            have := congrArg eC' (hc₂ z); simp only [map_add, map_zero] at this
            rw [← this]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
            · rw [dif_pos hlt_lb]
              dsimp only [q₁, j₁, LinearMap.comp_apply, LinearMap.proj_apply,
                LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
              rw [eC₀.symm_apply_apply]
            · exact hqL_eq (fun hL => fL_it (sh i b) lb 1 hL.1 z))
          (fun w l' p' h0 => by
            rcases hx₂ (fun _ => eC₀.symm w) (eL'.symm l') p' (eC'.injective (by
              simp only [map_add, map_zero]; rw [← h0]; congr 2
              · rw [dif_pos hlt_lb]; rfl
              · have := hqL_eq (eL'.symm l'); rw [eL'.apply_symm_apply] at this; exact this.symm))
              with ⟨z, hz1, hzL, hzP⟩
            refine ⟨z, eC₀.symm.injective ?_, ?_, hzP⟩
            · dsimp only [j₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                LinearMap.coe_mk, AddHom.coe_mk]
              rw [eC₀.symm_apply_apply]; exact congrFun hz1 ⟨hlt_lb⟩
            · apply eL'.symm.injective; ext ⟨hL⟩
              dsimp only [jL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                LinearMap.coe_mk, AddHom.coe_mk]
              rw [eL'.symm_apply_apply]; exact congrFun hzL ⟨hL⟩)
        let ePP0 := D.joinPi (fun t => Sum.inl (pm₁ t)) (fun t => Sum.inl (pm₂ t))
        have hePPc : ∀ c : Fin (k₁ + k₂),
            Fin.addCases (fun t => (Sum.inl (pm₁ t) : Fin e ⊕ (Fin e × Fin h)))
              (fun t => (Sum.inl (pm₂ t) : Fin e ⊕ (Fin e × Fin h))) c =
              (Sum.inl (Fin.addCases pm₁ pm₂ c) : Fin e ⊕ (Fin e × Fin h)) :=
          fun c => Fin.addCases (fun _ => by simp) (fun _ => by simp) c
        let ePP : ((∀ t, D.obj (Sum.inl (pm₁ t))) × (∀ t, D.obj (Sum.inl (pm₂ t)))) ≃ₗ[A]
            ∀ c : Fin (k₁ + k₂), D.obj (Sum.inl (Fin.addCases pm₁ pm₂ c)) :=
          ePP0.trans
            { toFun := fun f c => D.castD (hePPc c) (f c)
              invFun := fun g c => D.castD (hePPc c).symm (g c)
              left_inv := fun f => funext fun c =>
                (show ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
                    D.castD q2 (D.castD q1 u) = u from by
                  rintro _ _ rfl q2 _; cases q2; rfl) (hePPc c) (hePPc c).symm (f c)
              right_inv := fun g => funext fun c =>
                (show ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
                    D.castD q2 (D.castD q1 u) = u from by
                  rintro _ _ rfl q2 _; cases q2; rfl) (hePPc c).symm (hePPc c) (g c)
              map_add' := fun f₁ f₂ => funext fun c =>
                (show ∀ {x y} (q : x = y) (u v : D.obj x),
                    D.castD q (u + v) = D.castD q u + D.castD q v from by
                  rintro _ _ rfl _ _; rfl) (hePPc c) (f₁ c) (f₂ c)
              map_smul' := fun r f => funext fun c =>
                (show ∀ {x y} (q : x = y) (u : D.obj x),
                    D.castD q (r • u) = r • D.castD q u from by
                  rintro _ _ rfl _; rfl) (hePPc c) (f c) }
        let nR' : Bool := xor (!nL₁) (xor nR₂ nR₁)
        have hπR_eq : ∀ r : RMod i l 1,
            ((if nL₁ then (LinearMap.id : _ →ₗ[A] _) else -LinearMap.id).comp (q₁.comp πR₁)) r =
              (if hR : l.1 + 1 < h then
                (sgn nR').comp ((fL_it i ⟨l.1 + 1, hR⟩ (b + 1) (by omega)).comp
                  (LinearMap.proj ⟨hR⟩)) else 0) r := fun r => by
          dsimp only [πR₁]
          by_cases hR : l.1 + 1 < h
          · rw [dif_pos hR, dif_pos hR]
            have hb_l1 : b ≤ (⟨l.1 + 1, hR⟩ : Fin h).1 := by dsimp only; omega
            have hcomp : eC' (fL_it (sh i b) ⟨lb.1 + 1, hlt_lb⟩ 1 (by dsimp [lb]; omega)
                (eC₀.symm (fL_it i ⟨l.1 + 1, hR⟩ b hb_l1 (r ⟨hR⟩)))) =
                fL_it i ⟨l.1 + 1, hR⟩ (b + 1) (by dsimp only; omega) (r ⟨hR⟩) := by
              have h1 : ∀ (j : Fin e) (s : Fin h) (hs : 1 ≤ s.1) (x : D.obj (Sum.inr (j, s))),
                  fL_it j s 1 hs x = D.fL_it j s 1 hs x := fun _ _ _ _ => rfl
              have h2 : ∀ (w1 w2 : D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩))), w1 = w2 →
                  eC' (D.fL_it (sh i b) ⟨lb.1 + 1, hlt_lb⟩ 1 (by dsimp [lb]; omega)
                    (eC₀.symm w1)) =
                  D.castInr (u := (sh (sh i b) 1, ⟨l.1 + 1 - b - 1, by omega⟩))
                    (v := (sh i (b + 1), ⟨l.1 + 1 - (b + 1), by omega⟩))
                    (Prod.ext (hsh_add i b 1) (Fin.ext (by dsimp only; omega)))
                    (D.fL (sh i b) ⟨l.1 + 1 - b, by omega⟩ (by dsimp only; omega) w2) := by
                rintro w _ rfl
                have hw : eC₀.symm w = D.castInr heC₀.symm w :=
                  (show ∀ {u v} (q : u = v) (z : D.obj (Sum.inr v)),
                      (D.castInr q).symm z = D.castInr q.symm z from by
                    rintro _ _ rfl _; rfl) heC₀ w
                have hf1 : ∀ (i₀ : Fin e) (l₀ : Fin h) (hl1 : 1 ≤ l₀.1)
                    (z : D.obj (Sum.inr (i₀, l₀))),
                    D.fL_it i₀ l₀ 1 hl1 z =
                      D.castInr (v := (⟨(i₀.1 + 1) % e, Nat.mod_lt _ D.he⟩,
                          ⟨l₀.1 - 1, by have := l₀.2; omega⟩))
                        (Prod.ext (Fin.ext (by
                            dsimp only; rw [add_zero, Nat.mod_eq_of_lt i₀.2]))
                          (Fin.ext (by dsimp only; omega)))
                        (D.fL ⟨(i₀.1 + 0) % e, Nat.mod_lt _ D.he⟩
                          ⟨l₀.1 - 0, l₀.2⟩ (by dsimp only; omega)
                          (D.castInr (Prod.ext (Fin.ext (by
                            dsimp only; rw [add_zero, Nat.mod_eq_of_lt i₀.2]))
                            (Fin.ext (by dsimp only; omega))) z)) :=
                  fun _ _ _ _ => rfl
                rw [hw]; dsimp only [eC', LinearMap.comp_apply,
                  LinearEquiv.coe_toLinearMap]; rw [hf1]
                exact (show ∀ (j0 j1 i2 : Fin e) (_ : j0 = j1) (_ : sh j0 1 = i2)
                    (s1 s2 d2 d3 : Fin h)
                    (_ : s1 = s2) (_ : s1.1 - 1 = d2.1) (_ : d2 = d3)
                    (hs1 : 0 < s1.1) (hs2 : 0 < s2.1)
                    (hs1' : s1.1 - 1 < h) (hs2' : s2.1 - 1 < h)
                    (q0 : (j1, s2) = (j1, s1)) (q1 : (j1, s1) = (j0, s1))
                    (q2 : (sh j0 1, (⟨s1.1 - 1, hs1'⟩ : Fin h)) = (sh j1 1, d2))
                    (q3 : (sh j1 1, d2) = (i2, d3))
                    (q5 : (sh j1 1, (⟨s2.1 - 1, hs2'⟩ : Fin h)) = (i2, d3))
                    (w : D.obj (Sum.inr (j1, s2))),
                    D.castInr q3 (D.castInr q2 (D.fL j0 s1 hs1 (D.castInr q1 (D.castInr q0 w)))) =
                      D.castInr q5 (D.fL j1 s2 hs2 w) from by
                  rintro _ _ _ rfl rfl _ _ ⟨d2v, hd2⟩ _ rfl hd rfl _ _ _ _ q0 q1 q2 q3 q5 _
                  cases hd; cases q0; cases q1; cases q2; cases q3; cases q5; rfl)
                  (sh (sh i b) 0) (sh i b) (sh i (b + 1))
                  (hsh0 (sh i b)) ((congrArg (sh · 1) (hsh0 (sh i b))).trans (hsh_add i b 1))
                  ⟨lb.1 + 1, hlt_lb⟩ ⟨l.1 + 1 - b, by omega⟩
                  ⟨lb.1 + 1 - 1, by dsimp [lb]; omega⟩ ⟨l.1 + 1 - (b + 1), by omega⟩
                  (Fin.ext (by dsimp [lb]; omega)) rfl (Fin.ext (by dsimp [lb]; omega))
                  _ _ _ _ _ _ _ _ _ w
              exact h2 _ _ rfl
            dsimp only [q₁, LinearMap.comp_apply, LinearMap.proj_apply,
              LinearEquiv.coe_toLinearMap, nR']
            cases nL₁ <;> cases nR₂ <;> cases nR₁ <;> (
              simp only [sgn, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply,
                LinearMap.id_apply, map_neg, neg_neg, Bool.not_false, Bool.not_true,
                Bool.xor_false, Bool.xor_true]
              first | exact hcomp | exact congrArg Neg.neg hcomp)
          · rw [dif_neg hR, dif_neg hR]
            cases nL₁ <;> simp only [↓reduceIte, Bool.false_eq_true, LinearMap.comp_apply,
              LinearMap.zero_apply, map_zero]
        have hjL_eq : ∀ u : D.obj (Sum.inr (i, l)),
            jL (fL_it i l b hb_le u) = fun hL => fL_it i l (b + 1) hL.1 u := fun u => by
          ext hL; dsimp only [jL, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hfL_add i l b 1 hL.1]; rfl
        let πP' := (((if nL₁ then LinearMap.id else -LinearMap.id).comp (q₁.comp πP₁)).comp
            (LinearMap.fst A _ _) + (eC'.toLinearMap.comp πP₂).comp (LinearMap.snd A _ _)).comp
            ePP.symm.toLinearMap
        let ιP' := ePP.toLinearMap.comp (LinearMap.prod ιP₁ (ιP₂.comp (fL_it i l b hb_le)))
        refine ⟨k₁ + k₂, Fin.addCases pm₁ pm₂, nR', nL₂, ιP', πP',
          fun c' => by
            rcases hsp.1 c' with ⟨r, l', pp, h⟩
            exact ⟨r, l', ePP pp, by
              rw [← hπR_eq]; dsimp [πP']; rw [ePP.symm_apply_apply]; exact h⟩,
          fun u => by
            have := hsp.2.1 u; rw [hπR_eq, hjL_eq] at this
            dsimp [πP', ιP']; rw [ePP.symm_apply_apply]; exact this,
          fun r l' p' h0 => by
            rcases hsp.2.2.1 r l' (ePP.symm p') (by rwa [hπR_eq]) with ⟨u, h1, h2, h3⟩
            exact ⟨u, h1, (hjL_eq u).symm.trans h2,
              ePP.symm.injective (by dsimp [ιP']; rw [ePP.symm_apply_apply]; exact h3)⟩,
          fun y hy g hnb => ?_⟩
        rcases hl₁ y (fun a' ha' b' hb' hne hle hlt => hy a' ha' b' (by omega) hne hle hlt) g hnb
          with ⟨αR, αL, αP, hα⟩
        let αZ : D.obj (Sum.inr (sh i b, lb)) →ₗ[A] D.obj y :=
          αL.comp (LinearMap.pi fun _ => LinearMap.id)
        have hαZ_nb : ¬ Function.Bijective αZ := hnot_bij_ne
          (Ne.symm (hy 0 (by omega) b (by omega) (Or.inr (by omega)) (by omega)
            (by have := l.2; omega))) αZ
        rcases hl₂ y (fun a' ha' b' hb' hne _ _ => by omega) αZ hαZ_nb with ⟨βR, βL, βP, hβ⟩
        let β₁ : D.obj (Sum.inr (sh i b, ⟨l.1 + 1 - b, by omega⟩)) →ₗ[A] D.obj y :=
          (βR.comp (LinearMap.pi fun _ => LinearMap.id)).comp eC₀.symm.toLinearMap
        rcases hsp.2.2.2 g αR αZ αP hα β₁ (βL.comp eL'.symm.toLinearMap) βP (fun z => by
          rw [← hβ z]; congr 2
          · dsimp only [β₁, j₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [eC₀.symm_apply_apply]; rfl
          · dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            congr 1; ext hL; exact eL'.symm_apply_apply _ ▸ rfl) with ⟨γR, γL, γP, hγ⟩
        exact ⟨γR, γL, γP.comp ePP.symm.toLinearMap, fun u => by
          have hg := hγ u; rw [hjL_eq u] at hg; rw [← hg]
          dsimp only [ιP', LinearMap.comp_apply, LinearMap.prod_apply, LinearEquiv.coe_toLinearMap]
          rw [ePP.symm_apply_apply]; rfl⟩
  -- Step 2: `a × b` rectangle by induction on `a ≥ 1`, splicing `a × b` with column `1 × b`.
  exact hcol

private lemma MeshTubeData.mkRect {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (a : ℕ) (i : Fin e) (l : Fin h) (b : ℕ) (ha1 : 1 ≤ a) (ha2 : l.1 + a ≤ h)
      (hb1 : 1 ≤ b) (hb2 : b ≤ l.1 + 1), D.RectOK i l a b ha1 ha2 hb1 hb2 := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, hnot_bij_comp_mid, hmesh_not_split⟩
  -- Helper packaging an optional `R`, optional `L`, and finite list of projectives `ps` into `Fin
  -- m`.
  let joinPi {k₁ k₂ : ℕ} := D.joinPi (k₁ := k₁) (k₂ := k₂)
  have packProp := D.packProp
  let fR_it := D.fR_it
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  have hfR_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : l.1 + d < h), 1 ≤ d →
      ¬ Function.Bijective (fR_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    exact hnot_bij_comp_mid (D.fR i ⟨l.1 + d', by omega⟩ ⟨l.1 + (d' + 1), hd⟩
      (by dsimp; omega)) (fR_it i l d' (by omega))
      (Or.inl (hnot_bij_ne (fun he => by
        have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
        _))
  have hfL_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : d ≤ l.1), 1 ≤ d →
      ¬ Function.Bijective (fL_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    intro hbij
    have hpt : (sh (sh i d') 1, (⟨l.1 - d' - 1, by have := l.2; omega⟩ : Fin h)) =
        (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩) :=
      Prod.ext (hsh_add i d' 1) (Fin.ext (by dsimp; omega))
    let eqE : D.obj (Sum.inr (sh (sh i d') 1, ⟨l.1 - d' - 1, by have := l.2; omega⟩)) ≃ₗ[A]
        D.obj (Sum.inr (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩)) :=
      castInr hpt
    have hb2 : Function.Bijective
        ((D.fL (sh i d') ⟨l.1 - d', by have := l.2; omega⟩ (by dsimp; omega)).comp
          (fL_it i l d' (by omega))) :=
      ⟨fun a b hab => hbij.1 (show eqE _ = eqE _ from congrArg eqE hab),
       fun z => let ⟨a, ha⟩ := hbij.2 (eqE z); ⟨a, eqE.injective ha⟩⟩
    exact hnot_bij_comp_mid _ _ (Or.inl (hnot_bij_ne (fun he => by
      have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
      _)) hb2
  have hfL_add : ∀ (i : Fin e) (l : Fin h) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ l.1),
      fL_it i l (d₁ + d₂) hd =
        (castInr (Prod.ext (hsh_add i d₁ d₂) (Fin.ext (by dsimp; omega)))).toLinearMap.comp
          ((fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp only; omega)).comp
            (fL_it i l d₁ (by omega))) := by
    intro i l d₁ d₂; induction d₂ with
    | zero =>
      intro hd; apply LinearMap.ext; intro x
      change fL_it i l d₁ hd x =
        castInr _ (castInr _ (fL_it i l d₁ (by omega) x))
      have hcast : ∀ {u v w : Fin e × Fin h} (h1 : u = v) (h2 : v = w) (z : D.obj (Sum.inr u)),
          castInr h2 (castInr h1 z) = castInr (h1.trans h2) z := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hcast]; rfl
    | succ d₂ ih =>
      intro hd; apply LinearMap.ext; intro x
      have hih := LinearMap.congr_fun (ih (by omega)) x
      change castInr _ (D.fL (sh i (d₁ + d₂)) ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (by dsimp; omega) (fL_it i l (d₁ + d₂) (by omega) x)) =
        castInr _ (castInr _ (D.fL (sh (sh i d₁) d₂)
          ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ (by dsimp; omega)
          (fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
            (fL_it i l d₁ (by omega) x))))
      rw [hih]; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
        (fL_it i l d₁ (by omega) x) = y
      have aux : ∀ (j₁ j₂ : Fin e) (hj : j₁ = j₂) (k₁ k₂ : Fin h) (hk : k₁ = k₂)
          (h1 : 0 < k₁.1) (h2 : 0 < k₂.1) (u : Fin e × Fin h)
          (p1 : (sh j₂ 1, (⟨k₂.1 - 1, by have := k₂.2; omega⟩ : Fin h)) = u)
          (p2 : (sh j₁ 1, (⟨k₁.1 - 1, by have := k₁.2; omega⟩ : Fin h)) =
            (sh (sh i d₁) (d₂ + 1), ⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩))
          (p3 : (sh (sh i d₁) (d₂ + 1),
            (⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩ : Fin h)) = u)
          (z : D.obj (Sum.inr (j₁, k₁))),
          castInr p1 (D.fL j₂ k₂ h2 (castInr (Prod.ext hj hk) z)) =
            castInr p3 (castInr p2 (D.fL j₁ k₁ h1 z)) := by
        rintro j _ rfl k _ rfl h1 _ _ rfl p2 p3 z
        have : ∀ {a b : Fin e × Fin h} (q1 : a = b) (q2 : b = a) (w : D.obj (Sum.inr a)),
            castInr q2 (castInr q1 w) = w := by intro _ _ q1 q2 _; cases q1; rfl
        exact (this p2 p3 _).symm
      exact aux (sh (sh i d₁) d₂) (sh i (d₁ + d₂)) (hsh_add i d₁ d₂)
        ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (Fin.ext (Nat.sub_sub l.1 d₁ d₂)) _ _ _ _ _ _ y
  -- Two-step induction building `A × B` rectangular exact sequences (`1 ≤ a ≤ h - l`, `1 ≤ b ≤
  -- l+1`)
  -- via `exactSeq_splice`, carrying exact projective direct sums `∀ t : Fin k, D.obj (Sum.inl _)`.
  let RMod (i : Fin e) (l : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (l.1 + a < h), D.obj (Sum.inr (i, ⟨l.1 + a, hR.1⟩))
  let LMod (i : Fin e) (l : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ l.1), D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩))
  let rInt (i : Fin e) (l : Fin h) (a b : ℕ) (y : Fin e ⊕ (Fin e × Fin h)) : Prop :=
    ∀ a' < a, ∀ b' < b, (a' ≠ 0 ∨ b' ≠ 0) → b' ≤ l.1 + a' →
      ∀ hlt : l.1 + a' - b' < h, y ≠ Sum.inr (sh i b', ⟨l.1 + a' - b', hlt⟩)
  let RectOK := D.RectOK
  have hfL1 : ∀ (j : Fin e) (r : Fin h) (hr : 1 ≤ r.1) z,
      fL_it j r 1 hr z = D.fL j r hr z := fun j r hr z => by
    have hdef : fL_it j r 1 hr z =
        castInr (u := (sh (sh j 0) 1, ⟨r.1 - 0 - 1, by have := r.2; omega⟩))
          (v := (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩)) (Prod.ext (hsh_add j 0 1) rfl)
          (D.fL (sh j 0) ⟨r.1 - 0, r.2⟩ hr
            (castInr (u := (j, r)) (v := (sh j 0, ⟨r.1 - 0, r.2⟩))
              (Prod.ext (hsh0 j).symm rfl) z)) := rfl
    rw [hdef]
    exact (show ∀ (j' : Fin e) (_ : j' = j) (q1 : (j, r) = (j', r))
        (q2 : (sh j' 1, (⟨r.1 - 1, by have := r.2; omega⟩ : Fin h)) =
          (sh j 1, ⟨r.1 - 1, by have := r.2; omega⟩)),
        castInr q2 (D.fL j' r hr (castInr q1 z)) = D.fL j r hr z from by
      rintro _ rfl q1 q2; cases q1; cases q2; rfl) (sh j 0) (hsh0 j) _ _
  have hfR1_L : ∀ (i : Fin e) (l : Fin h) (ha2 : l.1 + 1 ≤ h) (hL : 1 ≤ l.1)
      (w : D.obj (Sum.inr (sh i 1, ⟨l.1 - 1, by have := l.2; omega⟩))),
      castInr (u := (sh i 1, ⟨l.1 - 1 + 1, by omega⟩)) (v := (sh i 1, ⟨l.1 + 1 - 1, by omega⟩))
        (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        (D.fR_it (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ 1 (by dsimp; omega) w) =
      D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w :=
    fun i l ha2 hL w =>
      (show ∀ (l' : Fin h) (_ : l' = l) (q : (sh i 1, l') = (sh i 1, l)) (p : l'.1 = l.1 - 1 + 1),
          castInr q (D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l' p w) =
            D.fR (sh i 1) ⟨l.1 - 1, by have := l.2; omega⟩ l (by dsimp; omega) w from by
        rintro _ rfl q _; cases q; rfl)
        ⟨l.1 - 1 + 1, by omega⟩ (Fin.ext (by dsimp; omega)) _ rfl
  have hcol := D.mkRect1b hinj
  have hrect : ∀ (a : ℕ) (i : Fin e) (l : Fin h) (b : ℕ) (ha1 : 1 ≤ a) (ha2 : l.1 + a ≤ h)
      (hb1 : 1 ≤ b) (hb2 : b ≤ l.1 + 1), RectOK i l a b ha1 ha2 hb1 hb2 := by
    intro a; induction a with
    | zero => intro _ _ _ ha1; omega
    | succ a iha =>
      intro i l b ha1 ha2 hb1 hb2
      rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hapos
      · exact hcol b i l ha2 hb1 hb2
      · have ha_lt : l.1 + a < h := by omega
        let la : Fin h := ⟨l.1 + a, ha_lt⟩
        rcases iha i l b hapos (by omega) hb1 hb2 with
          ⟨k₁, pm₁, nR₁, nL₁, ιP₁, πP₁, hs₁, hc₁, hx₁, hl₁⟩
        rcases hcol b i la (by dsimp [la]; omega) hb1 (by dsimp [la]; omega) with
          ⟨k₂, pm₂, nR₂, nL₂, ιP₂, πP₂, hs₂, hc₂, hx₂, hl₂⟩
        have hb_la : b ≤ la.1 := by dsimp [la]; omega
        have heC' : (sh i b, (⟨la.1 + 1 - b, by dsimp [la]; omega⟩ : Fin h)) =
            (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩) :=
          Prod.ext rfl (Fin.ext (by dsimp [la]; omega))
        let eC' : D.obj (Sum.inr (sh i b, ⟨la.1 + 1 - b, by dsimp [la]; omega⟩)) ≃ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩)) := castInr heC'
        have hcastInr_inv : ∀ {u v : Fin e × Fin h} (p : u = v) (q : v = u)
            (z : D.obj (Sum.inr u)), castInr q (castInr p z) = z := by intro _ _ p _ _; cases p; rfl
        let eR' : RMod i la 1 ≃ₗ[A] RMod i l (a + 1) :=
          { toFun := fun f hR =>
              have h1 : la.1 + 1 < h := by have := hR.1; dsimp [la]; omega
              castInr (u := (i, ⟨la.1 + 1, h1⟩)) (v := (i, ⟨l.1 + (a + 1), hR.1⟩))
                (Prod.ext rfl (Fin.ext (by dsimp [la]; omega))) (f ⟨h1⟩)
            invFun := fun g hR =>
              have h1 : l.1 + (a + 1) < h := by have := hR.1; dsimp [la] at this; omega
              castInr (u := (i, ⟨l.1 + (a + 1), h1⟩)) (v := (i, ⟨la.1 + 1, hR.1⟩))
                (Prod.ext rfl (Fin.ext (by dsimp [la]; omega))) (g ⟨h1⟩)
            left_inv := fun f => funext fun ⟨_⟩ => hcastInr_inv _ _ _
            right_inv := fun g => funext fun ⟨_⟩ => hcastInr_inv _ _ _
            map_add' := fun a₁ a₂ => funext fun _ => (castInr _).map_add (a₁ _) (a₂ _)
            map_smul' := fun c₁ a₁ => funext fun _ => (castInr _).map_smul c₁ (a₁ _) }
        let πL₁ : LMod i l b →ₗ[A] D.obj (Sum.inr (sh i b, ⟨l.1 + a - b, by omega⟩)) :=
          if hL : b ≤ l.1 then
            (sgn nL₁).comp ((castInr (u := (sh i b, ⟨l.1 - b + a, by omega⟩))
              (v := (sh i b, ⟨l.1 + a - b, by omega⟩))
              (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
              ((fR_it (sh i b) ⟨l.1 - b, by have := l.2; omega⟩ a (by dsimp; omega)).comp
                (LinearMap.proj ⟨hL⟩)))
          else 0
        let j₁ : D.obj (Sum.inr (i, la)) →ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + a - b, by omega⟩)) := fL_it i la b hb_la
        let jR : D.obj (Sum.inr (i, la)) →ₗ[A] RMod i l (a + 1) :=
          eR'.toLinearMap.comp
            ({ toFun := fun z hR => fR_it i la 1 hR.1 z
               map_add' := fun z₁ z₂ => funext fun hR => (fR_it i la 1 hR.1).map_add z₁ z₂
               map_smul' := fun r z => funext fun hR => (fR_it i la 1 hR.1).map_smul r z } :
              D.obj (Sum.inr (i, la)) →ₗ[A] RMod i la 1)
        let q₁ : D.obj (Sum.inr (sh i b, ⟨l.1 + a - b, by omega⟩)) →ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩)) :=
          eC'.toLinearMap.comp ((sgn nL₂).comp
            ((castInr (u := (sh i b, ⟨la.1 - b + 1, by dsimp [la]; omega⟩))
              (v := (sh i b, ⟨la.1 + 1 - b, by dsimp [la]; omega⟩))
              (Prod.ext rfl (Fin.ext (by dsimp only [la]; omega)))).toLinearMap.comp
              (fR_it (sh i b) ⟨la.1 - b, by dsimp [la]; omega⟩ 1 (by dsimp [la]; omega))))
        let qR : RMod i l (a + 1) →ₗ[A]
            D.obj (Sum.inr (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩)) :=
          if hR : l.1 + (a + 1) < h then
            (sgn nR₂).comp ((fL_it i ⟨l.1 + (a + 1), hR⟩ b (by
              have : b ≤ l.1 + 1 := hb2; dsimp only; omega)).comp
              (LinearMap.proj (PLift.up hR)))
          else 0
        have hqR_eq : ∀ r' : RMod i la 1, qR (eR' r') = eC' ((if hR : la.1 + 1 < h then
            (sgn nR₂).comp ((fL_it i ⟨la.1 + 1, hR⟩ b (by dsimp [la]; omega)).comp
              (LinearMap.proj ⟨hR⟩)) else 0) r') := fun r' => by
          by_cases hR : l.1 + (a + 1) < h
          · have hR' : la.1 + 1 < h := by dsimp [la]; omega
            dsimp only [qR, eC']; rw [dif_pos hR, dif_pos hR']
            have hsn : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
                (eq : X ≃ₗ[A] Y) (nb : Bool) (x : X), eq (sgn nb x) = sgn nb (eq x) :=
              fun eq nb x => by cases nb <;> simp [sgn]
            have heR : eR' r' ⟨hR⟩ = castInr (u := (i, ⟨la.1 + 1, hR'⟩))
                (v := (i, ⟨l.1 + (a + 1), hR⟩))
                (Prod.ext rfl (Fin.ext (by dsimp [la]; omega))) (r' ⟨hR'⟩) := rfl
            have hsr : castInr heC' (sgn nR₂
                (fL_it i ⟨la.1 + 1, hR'⟩ b (by dsimp [la]; omega) (r' ⟨hR'⟩))) =
              sgn nR₂ (castInr heC'
                (fL_it i ⟨la.1 + 1, hR'⟩ b (by dsimp [la]; omega) (r' ⟨hR'⟩))) :=
              hsn (castInr heC') nR₂ _
            change sgn nR₂ (fL_it i ⟨l.1 + (a + 1), hR⟩ b _ (eR' r' ⟨hR⟩)) =
              castInr heC' (sgn nR₂ (fL_it i ⟨la.1 + 1, hR'⟩ b _ (r' ⟨hR'⟩)))
            rw [heR, hsr]; refine congrArg (sgn nR₂) ?_
            dsimp only [fL_it, castInr]
            exact (show ∀ (s1 s2 : Fin h) (_ : s1 = s2)
                (hs1 : s1.1 - b < h) (hs2 : s2.1 - b < h)
                (hb_1 : b ≤ s1.1) (hb_2 : b ≤ s2.1)
                (q1 : (i, s1) = (i, s2))
                (q2 : (sh i b, (⟨s1.1 - b, hs1⟩ : Fin h)) = (sh i b, ⟨s2.1 - b, hs2⟩))
                (w : D.obj (Sum.inr (i, s1))),
                D.fL_it i s2 b hb_2 (D.castInr q1 w) = D.castInr q2 (D.fL_it i s1 b hb_1 w) from by
              rintro _ _ rfl _ _ _ _ q1 q2 _; cases q1; cases q2; rfl)
              ⟨la.1 + 1, hR'⟩ ⟨l.1 + (a + 1), hR⟩ (Fin.ext (by dsimp [la]; omega))
              _ _ _ _ _ _ (r' ⟨hR'⟩)
          · have hR' : ¬ la.1 + 1 < h := by dsimp [la]; omega
            dsimp only [qR]; rw [dif_neg hR, dif_neg hR']; simp
        have hsp := exactSeq_splice nR₁
          (ιR := { toFun := fun u hL => fL_it i l b hL.1 u
                   map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                   map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ })
          (ιZ := fR_it i l a ha_lt) (ιP := ιP₁) (πR := πL₁) (πP := πP₁)
          (j₁ := j₁) (jL := jR) (jP := ιP₂) (q₁ := q₁) (qL := qR)
          (qP := eC'.toLinearMap.comp πP₂)
          (fun c => by
            rcases hs₁ c with ⟨r, z, p, h⟩
            refine ⟨z, r ⟨ha_lt⟩, p, ?_⟩; rw [← h, dif_pos ha_lt]
            cases nR₁ <;> (
              simp only [j₁, la, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
                LinearMap.proj_apply, LinearMap.neg_apply, LinearMap.id_apply]
              abel))
          (fun u => by
            rw [← hc₁ u, dif_pos ha_lt]
            cases nR₁ <;> (
              simp only [j₁, la, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
                LinearMap.proj_apply, LinearMap.neg_apply, LinearMap.id_apply,
                LinearMap.coe_mk, AddHom.coe_mk]
              abel))
          (fun z r p h0 => by
            rcases hx₁ (fun _ => r) z p (by
              rw [← h0, dif_pos ha_lt]
              cases nR₁ <;> (
                simp only [j₁, la, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
                  LinearMap.proj_apply, LinearMap.neg_apply, LinearMap.id_apply]
                abel))
              with ⟨u, h1, h2, h3⟩
            exact ⟨u, h2, congrFun h1 ⟨ha_lt⟩, h3⟩)
          (fun c' => by
            rcases hs₂ (eC'.symm c') with ⟨r', w, p', h⟩
            refine ⟨w ⟨hb_la⟩, eR' r', p', ?_⟩
            rw [hqR_eq]; have h1 := congrArg eC' h
            rw [map_add, map_add, eC'.apply_symm_apply] at h1; rw [← h1, dif_pos hb_la]
            dsimp only [q₁, sgn, fL_it, fR_it, castInr, sh, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
            abel)
          (fun z => by
            have h1 := congrArg eC' (hc₂ z)
            rw [map_add, map_add, map_zero] at h1; rw [← h1]
            rw [show qR (jR z) = _ from hqR_eq (fun hR => fR_it i la 1 hR.1 z), dif_pos hb_la]
            exact congrArg (· + _) (add_comm _ _))
          (fun w r' p' h0 => by
            rcases hx₂ (eR'.symm r') (fun _ => w) p' (eC'.injective (by
              rw [map_add, map_add, map_zero, ← h0]
              have hr := hqR_eq (eR'.symm r'); rw [eR'.apply_symm_apply] at hr
              rw [hr, dif_pos hb_la]
              dsimp only [q₁, sgn, fL_it, fR_it, castInr, sh, LinearMap.comp_apply,
                LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
              abel))
              with ⟨z, hzR, hz1, hzP⟩
            exact ⟨z, congrFun hz1 ⟨hb_la⟩,
              by dsimp only [jR, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
                 change eR' _ = r'; rw [hzR, eR'.apply_symm_apply], hzP⟩)
        let ePP0 := D.joinPi (fun t => Sum.inl (pm₁ t)) (fun t => Sum.inl (pm₂ t))
        have hePPc : ∀ c : Fin (k₁ + k₂),
            Fin.addCases (fun t => (Sum.inl (pm₁ t) : Fin e ⊕ (Fin e × Fin h)))
              (fun t => (Sum.inl (pm₂ t) : Fin e ⊕ (Fin e × Fin h))) c =
              (Sum.inl (Fin.addCases pm₁ pm₂ c) : Fin e ⊕ (Fin e × Fin h)) :=
          fun c => Fin.addCases (fun _ => by simp) (fun _ => by simp) c
        let ePP : ((∀ t, D.obj (Sum.inl (pm₁ t))) × (∀ t, D.obj (Sum.inl (pm₂ t)))) ≃ₗ[A]
            ∀ c : Fin (k₁ + k₂), D.obj (Sum.inl (Fin.addCases pm₁ pm₂ c)) :=
          ePP0.trans
            { toFun := fun f c => D.castD (hePPc c) (f c)
              invFun := fun g c => D.castD (hePPc c).symm (g c)
              left_inv := fun f => funext fun c => by
                exact (show ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
                    D.castD q2 (D.castD q1 u) = u from by
                  rintro _ _ rfl q2 _; cases q2; rfl) (hePPc c) (hePPc c).symm (f c)
              right_inv := fun g => funext fun c => by
                exact (show ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
                    D.castD q2 (D.castD q1 u) = u from by
                  rintro _ _ rfl q2 _; cases q2; rfl) (hePPc c).symm (hePPc c) (g c)
              map_add' := fun f₁ f₂ => funext fun c =>
                (show ∀ {x y} (q : x = y) (u v : D.obj x),
                    D.castD q (u + v) = D.castD q u + D.castD q v from by
                  rintro _ _ rfl _ _; rfl) (hePPc c) (f₁ c) (f₂ c)
              map_smul' := fun r f => funext fun c =>
                (show ∀ {x y} (q : x = y) (u : D.obj x),
                    D.castD q (r • u) = r • D.castD q u from by
                  rintro _ _ rfl _; rfl) (hePPc c) (f c) }
        let nL' : Bool := xor (!nR₁) (xor nL₂ nL₁)
        have hπL_eq : ∀ z : LMod i l b,
            ((if nR₁ then (LinearMap.id : _ →ₗ[A] _) else -LinearMap.id).comp (q₁.comp πL₁)) z =
              (if hL : b ≤ l.1 then
                (sgn nL').comp ((D.castInr (u := (sh i b, ⟨l.1 - b + (a + 1), by omega⟩))
                  (v := (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩))
                  (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
                  ((D.fR_it (sh i b) ⟨l.1 - b, by have := l.2; omega⟩ (a + 1)
                    (by dsimp only; omega)).comp
                    (LinearMap.proj (R := A) (φ := fun _ : PLift (b ≤ l.1) =>
                      D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩)))
                      (PLift.up hL)))) else 0) z := fun z => by
          dsimp only [πL₁]
          by_cases hL : b ≤ l.1
          · rw [dif_pos hL, dif_pos hL]
            have hcomp : ∀ w : D.obj (Sum.inr (sh i b, ⟨l.1 - b + a, by omega⟩)),
                eC' (D.castInr (u := (sh i b, ⟨la.1 - b + 1, by dsimp [la]; omega⟩))
                  (v := (sh i b, ⟨la.1 + 1 - b, by dsimp [la]; omega⟩))
                  (Prod.ext rfl (Fin.ext (by dsimp only [la]; omega)))
                  (D.fR (sh i b) ⟨la.1 - b, by dsimp [la]; omega⟩
                    ⟨la.1 - b + 1, by dsimp [la]; omega⟩ rfl
                    (D.castInr (u := (sh i b, ⟨l.1 - b + a, by omega⟩))
                      (v := (sh i b, ⟨l.1 + a - b, by omega⟩))
                      (Prod.ext rfl (Fin.ext (by dsimp only; omega))) w))) =
                D.castInr (u := (sh i b, ⟨l.1 - b + (a + 1), by omega⟩))
                  (v := (sh i b, ⟨l.1 + (a + 1) - b, by omega⟩))
                  (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
                  (D.fR (sh i b) ⟨l.1 - b + a, by omega⟩ ⟨l.1 - b + (a + 1), by omega⟩
                    (by dsimp; omega) w) := by
              intro w; dsimp only [eC', la, castInr]
              exact (show ∀ (u1 u2 v1 v2 c1 c2 : Fin h)
                  (_ : u1 = u2) (_ : v1 = v2) (_ : c1 = c2)
                  (p1 : v1.1 = u1.1 + 1) (p2 : v2.1 = u2.1 + 1)
                  (q1 : (sh i b, u1) = (sh i b, u2)) (q2 : (sh i b, v2) = (sh i b, c1))
                  (q3 : (sh i b, c1) = (sh i b, c2)) (q4 : (sh i b, v1) = (sh i b, c2))
                  (w : D.obj (Sum.inr (sh i b, u1))),
                  D.castInr q3 (D.castInr q2 (D.fR (sh i b) u2 v2 p2 (D.castInr q1 w))) =
                    D.castInr q4 (D.fR (sh i b) u1 v1 p1 w) from by
                rintro _ _ _ _ _ _ rfl rfl rfl _ _ q1 q2 q3 q4 _
                cases q1; cases q2; cases q3; cases q4; rfl)
                ⟨l.1 - b + a, _⟩ ⟨la.1 - b, _⟩ ⟨l.1 - b + (a + 1), _⟩ ⟨la.1 - b + 1, _⟩
                ⟨la.1 + 1 - b, _⟩ ⟨l.1 + (a + 1) - b, _⟩
                (Fin.ext (by dsimp [la]; omega)) (Fin.ext (by dsimp [la]; omega))
                (Fin.ext (by dsimp [la]; omega)) _ _ _ _ _ _ w
            dsimp only [q₁, fR_it, MeshTubeData.fR_it, castInr, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, nL']
            cases nR₁ <;> cases nL₂ <;> cases nL₁ <;> (
              simp only [sgn, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply,
                LinearMap.id_apply, map_neg, neg_neg, Bool.not_false, Bool.not_true,
                Bool.xor_false, Bool.xor_true]
              first | exact hcomp _ | exact congrArg Neg.neg (hcomp _))
          · rw [dif_neg hL, dif_neg hL]
            cases nR₁ <;> simp only [↓reduceIte, Bool.false_eq_true, LinearMap.comp_apply,
              LinearMap.zero_apply, map_zero]
        have hjR_eq : ∀ u : D.obj (Sum.inr (i, l)),
            jR (fR_it i l a ha_lt u) = fun hR => fR_it i l (a + 1) hR.1 u := fun u => by
          ext hR; dsimp only [jR, eR', fR_it, la, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply]
          exact (show ∀ (v1 v2 : Fin h) (_ : v1 = v2)
              (p1 : v1.1 = (⟨l.1 + a, ha_lt⟩ : Fin h).1 + 1)
              (p2 : v2.1 = (⟨l.1 + a, ha_lt⟩ : Fin h).1 + 1)
              (q : (i, v1) = (i, v2)) (w : D.obj (Sum.inr (i, ⟨l.1 + a, ha_lt⟩))),
              castInr q (D.fR i ⟨l.1 + a, ha_lt⟩ v1 p1 w) = D.fR i ⟨l.1 + a, ha_lt⟩ v2 p2 w from by
            rintro _ _ rfl _ _ q _; cases q; rfl)
            ⟨la.1 + 1, _⟩ ⟨l.1 + (a + 1), hR.1⟩ (Fin.ext (by dsimp [la]; omega)) _ _ _
            (fR_it i l a ha_lt u)
        let πP' := (((if nR₁ then LinearMap.id else -LinearMap.id).comp (q₁.comp πP₁)).comp
            (LinearMap.fst A _ _) + (eC'.toLinearMap.comp πP₂).comp (LinearMap.snd A _ _)).comp
            ePP.symm.toLinearMap
        let ιP' := ePP.toLinearMap.comp (LinearMap.prod ιP₁ (ιP₂.comp (fR_it i l a ha_lt)))
        refine ⟨k₁ + k₂, Fin.addCases pm₁ pm₂, nR₂, nL', ιP', πP',
          fun c' => by
            rcases hsp.1 c' with ⟨z, r', pp, h⟩
            refine ⟨r', z, ePP pp, ?_⟩
            rw [← hπL_eq]; dsimp only [πP', qR, fL_it, LinearMap.comp_apply, LinearMap.add_apply,
              LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap] at h ⊢
            rw [ePP.symm_apply_apply, ← h]; abel,
          fun u => by
            have h0 := hsp.2.1 u; rw [hπL_eq, hjR_eq] at h0
            have hP : πP' (ιP' u) =
                ((if nR₁ then LinearMap.id else -LinearMap.id).comp (q₁.comp πP₁)) (ιP₁ u) +
                  (eC'.toLinearMap.comp πP₂) (ιP₂ (fR_it i l a ha_lt u)) := by
              have he : ePP.symm (ιP' u) = (ιP₁ u, ιP₂ (fR_it i l a ha_lt u)) :=
                ePP.symm_apply_apply _
              dsimp only [πP', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
              rw [he]; rfl
            rw [hP]
            dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
              LinearMap.snd_apply] at h0 ⊢
            exact ((congrArg (· + _) (add_comm _ _)).trans h0),
          fun r' z p' h0 => by
            rcases hsp.2.2.1 z r' (ePP.symm p') (by rw [hπL_eq, ← h0]; abel) with ⟨u, h1, h2, h3⟩
            exact ⟨u, (hjR_eq u).symm.trans h2, h1,
              ePP.symm.injective (by dsimp [ιP']; rw [ePP.symm_apply_apply]; exact h3)⟩,
          fun y hy g hnb => ?_⟩
        rcases hl₁ y (fun a' ha' b' hb' hne hle hlt => hy a' (by omega) b' hb' hne hle hlt) g hnb
          with ⟨αR, αL, αP, hα⟩
        let αZ : D.obj (Sum.inr (i, la)) →ₗ[A] D.obj y :=
          αR.comp (LinearMap.pi fun _ => LinearMap.id)
        have hαZ_nb : ¬ Function.Bijective αZ := hnot_bij_ne
          (Ne.symm (by
            have h0 := hy a (Nat.lt_succ_self a) 0 hb1 (Or.inl (by omega)) (Nat.zero_le _) ha_lt
            dsimp only [sh] at h0; simpa only [add_zero, Nat.sub_zero, Nat.mod_eq_of_lt i.2] using
              h0))
          αZ
        rcases hl₂ y (fun a' ha' b' hb' hne hle hlt => by
          have : a' = 0 := by omega
          subst this; simpa [la, add_zero] using
            hy a (by omega) b' hb' (Or.inl (by omega)) (by dsimp [la] at hle; omega)
              (by dsimp [la] at hlt; omega)) αZ hαZ_nb with ⟨βR, βL, βP, hβ⟩
        let β₁ : D.obj (Sum.inr (sh i b, ⟨l.1 + a - b, by omega⟩)) →ₗ[A] D.obj y :=
          βL.comp (LinearMap.pi fun _ => LinearMap.id)
        rcases hsp.2.2.2 g αL αZ αP (fun u => by
            have h1 : αR (fun _ => fR_it i l a ha_lt u) + αL (fun hL => fL_it i l b hL.1 u) +
              αP (ιP₁ u) = g u := hα u
            have hZ : αZ (fR_it i l a ha_lt u) = αR (fun _ => fR_it i l a ha_lt u) := rfl
            change αL (fun hL => fL_it i l b hL.1 u) + αZ (fR_it i l a ha_lt u) +
              αP (ιP₁ u) = g u
            rw [hZ, ← h1]; abel)
          β₁ (βR.comp eR'.symm.toLinearMap) βP (fun z => by
            have h1 : βR (fun hR => fR_it i la 1 hR.1 z) +
              βL (fun _ => fL_it i la b (by dsimp [la]; omega) z) + βP (ιP₂ z) = αZ z := hβ z
            have hB1 : β₁ (j₁ z) = βL (fun _ => fL_it i la b (by dsimp [la]; omega) z) := rfl
            have hjR' : (βR.comp eR'.symm.toLinearMap) (jR z) =
                βR (fun hR => fR_it i la 1 hR.1 z) :=
              congrArg βR (eR'.symm_apply_apply (fun hR => fR_it i la 1 hR.1 z))
            change β₁ (j₁ z) + (βR.comp eR'.symm.toLinearMap) (jR z) + βP (ιP₂ z) = αZ z
            rw [hB1, hjR', ← h1]; abel)
          with ⟨γL, γR, γP, hγ⟩
        exact ⟨γR, γL, γP.comp ePP.symm.toLinearMap, fun u => by
          dsimp [ιP']; rw [ePP.symm_apply_apply, ← hjR_eq u, ← hγ u]; abel⟩
  exact hrect

private lemma MeshTubeData.fL_helpers {K A : Type u} [Field K] [Ring A] [Algebra K A] {e h : ℕ}
    (D : MeshTubeData K A e h) :
    let _ := D.instAG; let _ := D.instModA
    let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
    (∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : l.1 + d < h), 1 ≤ d →
      ¬ Function.Bijective (D.fR_it i l d hd)) ∧
    (∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : d ≤ l.1), 1 ≤ d →
      ¬ Function.Bijective (D.fL_it i l d hd)) ∧
    (∀ (i : Fin e) (l : Fin h) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ l.1),
      D.fL_it i l (d₁ + d₂) hd =
        (D.castInr (Prod.ext
          (Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc]))
          (Fin.ext (by dsimp; omega)))).toLinearMap.comp
          ((D.fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp only; omega)).comp
            (D.fL_it i l d₁ (by omega)))) := by
  let _ := D.instAG; let _ := D.instModA
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  rcases D.not_bij_helpers with ⟨_, _, hnot_bij_ne, hnot_bij_comp_mid, _⟩
  let fR_it := D.fR_it
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  have hfR_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : l.1 + d < h), 1 ≤ d →
      ¬ Function.Bijective (fR_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    exact hnot_bij_comp_mid (D.fR i ⟨l.1 + d', by omega⟩ ⟨l.1 + (d' + 1), hd⟩
      (by dsimp; omega)) (fR_it i l d' (by omega))
      (Or.inl (hnot_bij_ne (fun he => by
        have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
        _))
  have hfL_nb : ∀ (i : Fin e) (l : Fin h) (d : ℕ) (hd : d ≤ l.1), 1 ≤ d →
      ¬ Function.Bijective (fL_it i l d hd) := fun i l d hd hd1 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    intro hbij
    have hpt : (sh (sh i d') 1, (⟨l.1 - d' - 1, by have := l.2; omega⟩ : Fin h)) =
        (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩) :=
      Prod.ext (hsh_add i d' 1) (Fin.ext (by dsimp; omega))
    let eqE : D.obj (Sum.inr (sh (sh i d') 1, ⟨l.1 - d' - 1, by have := l.2; omega⟩)) ≃ₗ[A]
        D.obj (Sum.inr (sh i (d' + 1), ⟨l.1 - (d' + 1), by have := l.2; omega⟩)) :=
      castInr hpt
    have hb2 : Function.Bijective
        ((D.fL (sh i d') ⟨l.1 - d', by have := l.2; omega⟩ (by dsimp; omega)).comp
          (fL_it i l d' (by omega))) :=
      ⟨fun a b hab => hbij.1 (show eqE _ = eqE _ from congrArg eqE hab),
       fun z => let ⟨a, ha⟩ := hbij.2 (eqE z); ⟨a, eqE.injective ha⟩⟩
    exact hnot_bij_comp_mid _ _ (Or.inl (hnot_bij_ne (fun he => by
      have := congrArg (fun x : Fin e × Fin h => x.2.1) (Sum.inr.inj he); dsimp at this; omega)
      _)) hb2
  have hfL_add : ∀ (i : Fin e) (l : Fin h) (d₁ d₂ : ℕ) (hd : d₁ + d₂ ≤ l.1),
      fL_it i l (d₁ + d₂) hd =
        (castInr (Prod.ext (hsh_add i d₁ d₂) (Fin.ext (by dsimp; omega)))).toLinearMap.comp
          ((fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp only; omega)).comp
            (fL_it i l d₁ (by omega))) := by
    intro i l d₁ d₂; induction d₂ with
    | zero =>
      intro hd; apply LinearMap.ext; intro x
      change fL_it i l d₁ hd x =
        castInr _ (castInr _ (fL_it i l d₁ (by omega) x))
      have hcast : ∀ {u v w : Fin e × Fin h} (h1 : u = v) (h2 : v = w) (z : D.obj (Sum.inr u)),
          castInr h2 (castInr h1 z) = castInr (h1.trans h2) z := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hcast]; rfl
    | succ d₂ ih =>
      intro hd; apply LinearMap.ext; intro x
      have hih := LinearMap.congr_fun (ih (by omega)) x
      change castInr _ (D.fL (sh i (d₁ + d₂)) ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (by dsimp; omega) (fL_it i l (d₁ + d₂) (by omega) x)) =
        castInr _ (castInr _ (D.fL (sh (sh i d₁) d₂)
          ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ (by dsimp; omega)
          (fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
            (fL_it i l d₁ (by omega) x))))
      rw [hih]; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize fL_it (sh i d₁) ⟨l.1 - d₁, by have := l.2; omega⟩ d₂ (by dsimp; omega)
        (fL_it i l d₁ (by omega) x) = y
      have aux : ∀ (j₁ j₂ : Fin e) (hj : j₁ = j₂) (k₁ k₂ : Fin h) (hk : k₁ = k₂)
          (h1 : 0 < k₁.1) (h2 : 0 < k₂.1) (u : Fin e × Fin h)
          (p1 : (sh j₂ 1, (⟨k₂.1 - 1, by have := k₂.2; omega⟩ : Fin h)) = u)
          (p2 : (sh j₁ 1, (⟨k₁.1 - 1, by have := k₁.2; omega⟩ : Fin h)) =
            (sh (sh i d₁) (d₂ + 1), ⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩))
          (p3 : (sh (sh i d₁) (d₂ + 1),
            (⟨l.1 - d₁ - (d₂ + 1), by have := l.2; omega⟩ : Fin h)) = u)
          (z : D.obj (Sum.inr (j₁, k₁))),
          castInr p1 (D.fL j₂ k₂ h2 (castInr (Prod.ext hj hk) z)) =
            castInr p3 (castInr p2 (D.fL j₁ k₁ h1 z)) := by
        rintro j _ rfl k _ rfl h1 _ _ rfl p2 p3 z
        have : ∀ {a b : Fin e × Fin h} (q1 : a = b) (q2 : b = a) (w : D.obj (Sum.inr a)),
            castInr q2 (castInr q1 w) = w := by intro _ _ q1 q2 _; cases q1; rfl
        exact (this p2 p3 _).symm
      exact aux (sh (sh i d₁) d₂) (sh i (d₁ + d₂)) (hsh_add i d₁ d₂)
        ⟨l.1 - d₁ - d₂, by have := l.2; omega⟩ ⟨l.1 - (d₁ + d₂), by have := l.2; omega⟩
        (Fin.ext (Nat.sub_sub l.1 d₁ d₂)) _ _ _ _ _ _ y
  exact ⟨hfR_nb, hfL_nb, hfL_add⟩

private noncomputable def MeshTubeData.mkPiR {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h) (i : Fin e) (l : Fin h) {p : ℕ}
    (af bf : Fin (p + 1) → ℕ)
    (hap_pos : ∀ t : Fin p, 1 ≤ af t.succ) (haf_le : ∀ t : Fin (p + 1), af t ≤ h - l.1)
    (hbp_pos : ∀ t : Fin p, 1 ≤ bf t.castSucc) (hbf_le : ∀ t : Fin (p + 1), bf t ≤ l.1 + 1)
    (k : ℕ) (hk : k ≤ p) (negLast : Bool) :
    let _ := D.instAG; let _ := D.instModA
    let sh : Fin e → ℕ → Fin e := fun j r => ⟨(j.1 + r) % e, Nat.mod_lt _ D.he⟩
    let cokFn : Fin p → Fin e × Fin h := fun t =>
      (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
        have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; omega⟩)
    (∀ hR : PLift (l.1 + af ⟨k, by omega⟩ < h),
      D.obj (Sum.inr (i, ⟨l.1 + af ⟨k, by omega⟩, hR.1⟩))) →ₗ[A]
      ∀ t : Fin k, D.obj (Sum.inr (cokFn ⟨t.1, by omega⟩)) := by
  let _ := D.instAG; let _ := D.instModA
  let sh : Fin e → ℕ → Fin e := fun j r => ⟨(j.1 + r) % e, Nat.mod_lt _ D.he⟩
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  let RMod (j : Fin e) (r : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (r.1 + a < h), D.obj (Sum.inr (j, ⟨r.1 + a, hR.1⟩))
  let cokFn : Fin p → Fin e × Fin h := fun t =>
    (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
      have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; omega⟩)
  let ak := af ⟨k, by omega⟩
  let ck : Fin k → Fin e × Fin h := fun t => cokFn ⟨t.1, by omega⟩
  exact
    { toFun := fun r t =>
        if hlast : t.1 + 1 = k then
          if hR : l.1 + ak < h then
            have htk : (⟨t.1, by omega⟩ : Fin p).succ = ⟨k, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hbt : bf ⟨t.1, by omega⟩ ≤ l.1 + ak := by
              have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
              rw [htk] at this; omega
            castInr (u := (sh i (bf ⟨t.1, by omega⟩),
                ⟨l.1 + ak - bf ⟨t.1, by omega⟩, by omega⟩)) (v := ck t)
              (Prod.ext rfl (Fin.ext (by
                have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
                change l.1 + ak - bf ⟨t.1, by omega⟩ =
                  l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                rw [hafe])))
              (sgn negLast (fL_it i ⟨l.1 + ak, hR⟩ (bf ⟨t.1, by omega⟩) hbt (r ⟨hR⟩)))
          else 0
        else 0
      map_add' := fun r₁ r₂ => funext fun t => by
        let fn (r : RMod i l ak) : D.obj (Sum.inr (ck t)) :=
          if h1 : t.1 + 1 = k then
            if h2 : l.1 + ak < h then
              have htk : (⟨t.1, by omega⟩ : Fin p).succ = ⟨k, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hbt : bf ⟨t.1, by omega⟩ ≤ l.1 + ak := by
                have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
                rw [htk] at this; omega
              castInr (u := (sh i (bf ⟨t.1, by omega⟩),
                  ⟨l.1 + ak - bf ⟨t.1, by omega⟩, by omega⟩)) (v := ck t)
                (Prod.ext rfl (Fin.ext (by
                  have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
                  change l.1 + ak - bf ⟨t.1, by omega⟩ =
                    l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                  rw [hafe])))
                (sgn negLast (fL_it i ⟨l.1 + ak, h2⟩ (bf ⟨t.1, by omega⟩) hbt (r ⟨h2⟩)))
            else 0
          else 0
        change fn (r₁ + r₂) = fn r₁ + fn r₂; dsimp only [fn]
        by_cases h1 : t.1 + 1 = k
        · rw [dif_pos h1, dif_pos h1, dif_pos h1]
          by_cases h2 : l.1 + ak < h
          · rw [dif_pos h2, dif_pos h2, dif_pos h2]
            let f0 := fL_it i ⟨l.1 + ak, h2⟩ (bf ⟨t.1, by omega⟩)
              (by have htk : (⟨t.1, by omega⟩ : Fin p).succ = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have h1 : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                  have h2 : 1 ≤ af (⟨t.1, by omega⟩ : Fin p).succ := hap_pos ⟨t.1, by omega⟩
                  have h3 : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
                  exact le_trans h1 (Nat.add_le_add_left (h3 ▸ h2) l.1))
            have hm1 : f0 ((r₁ + r₂) ⟨h2⟩) = f0 (r₁ ⟨h2⟩) + f0 (r₂ ⟨h2⟩) :=
              f0.map_add (r₁ ⟨h2⟩) (r₂ ⟨h2⟩)
            dsimp only [f0] at hm1
            rw [hm1, (sgn negLast).map_add, map_add]
          · rw [dif_neg h2, dif_neg h2, dif_neg h2, add_zero]
        · rw [dif_neg h1, dif_neg h1, dif_neg h1, add_zero]
      map_smul' := fun c r => funext fun t => by
        let fn (r : RMod i l ak) : D.obj (Sum.inr (ck t)) :=
          if h1 : t.1 + 1 = k then
            if h2 : l.1 + ak < h then
              have htk : (⟨t.1, by omega⟩ : Fin p).succ = ⟨k, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hbt : bf ⟨t.1, by omega⟩ ≤ l.1 + ak := by
                have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
                rw [htk] at this; omega
              castInr (u := (sh i (bf ⟨t.1, by omega⟩),
                  ⟨l.1 + ak - bf ⟨t.1, by omega⟩, by omega⟩)) (v := ck t)
                (Prod.ext rfl (Fin.ext (by
                  have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
                  change l.1 + ak - bf ⟨t.1, by omega⟩ =
                    l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                  rw [hafe])))
                (sgn negLast (fL_it i ⟨l.1 + ak, h2⟩ (bf ⟨t.1, by omega⟩) hbt (r ⟨h2⟩)))
            else 0
          else 0
        change fn (c • r) = c • fn r; dsimp only [fn]
        by_cases h1 : t.1 + 1 = k
        · rw [dif_pos h1, dif_pos h1]
          by_cases h2 : l.1 + ak < h
          · rw [dif_pos h2, dif_pos h2]
            let f0 := fL_it i ⟨l.1 + ak, h2⟩ (bf ⟨t.1, by omega⟩)
              (by have htk : (⟨t.1, by omega⟩ : Fin p).succ = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have h1 : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                  have h2 : 1 ≤ af (⟨t.1, by omega⟩ : Fin p).succ := hap_pos ⟨t.1, by omega⟩
                  have h3 : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
                  exact le_trans h1 (Nat.add_le_add_left (h3 ▸ h2) l.1))
            have hm1 : f0 ((c • r) ⟨h2⟩) = c • f0 (r ⟨h2⟩) := f0.map_smul c (r ⟨h2⟩)
            dsimp only [f0] at hm1
            rw [hm1, (sgn negLast).map_smul, map_smul]
          · rw [dif_neg h2, dif_neg h2, smul_zero]
        · rw [dif_neg h1, dif_neg h1, smul_zero] }
private noncomputable def MeshTubeData.mkLiftL {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h p : ℕ} (D : MeshTubeData K A e h) (i : Fin e) (l : Fin h)
    (af bf : Fin (p + 1) → ℕ)
    (hmono : ∀ t : Fin p, af t.castSucc < af t.succ ∧ bf t.succ < bf t.castSucc)
    (hap_pos : ∀ t : Fin p, 1 ≤ af t.succ) (haf_le : ∀ t : Fin (p + 1), af t ≤ h - l.1)
    (hbp_pos : ∀ t : Fin p, 1 ≤ bf t.castSucc) (hbf_le : ∀ t : Fin (p + 1), bf t ≤ l.1 + 1)
    (k : ℕ) (hk : k < p) (nLast : Bool) :
    let _ := D.instAG; let _ := D.instModA
    let sh : Fin e → ℕ → Fin e := fun j r => ⟨(j.1 + r) % e, Nat.mod_lt _ D.he⟩
    let tk : Fin p := ⟨k, hk⟩
    let ak := af tk.castSucc; let bk := bf tk.castSucc
    let hak_lt : l.1 + ak < h := by have := (hmono tk).1; have := haf_le tk.succ; omega
    let lk : Fin h := ⟨l.1 + ak, hak_lt⟩
    let cokFn : Fin p → Fin e × Fin h := fun t =>
      (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
        have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; omega⟩)
    (∀ _ : PLift (bk ≤ lk.1), D.obj (Sum.inr (sh i bk, ⟨lk.1 - bk, by have := lk.2; omega⟩))) →ₗ[A]
      ∀ t : Fin k, D.obj (Sum.inr (cokFn ⟨t.1, by omega⟩)) := by
  let _ := D.instAG; let _ := D.instModA
  let sh : Fin e → ℕ → Fin e := fun j r => ⟨(j.1 + r) % e, Nat.mod_lt _ D.he⟩
  have hsh_add : ∀ (j : Fin e) a b, sh (sh j a) b = sh j (a + b) := fun j a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  let LMod (j : Fin e) (r : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ r.1), D.obj (Sum.inr (sh j b, ⟨r.1 - b, by have := r.2; omega⟩))
  let tk : Fin p := ⟨k, hk⟩
  let ak := af tk.castSucc; let bk := bf tk.castSucc
  have hak_lt : l.1 + ak < h := by have := (hmono tk).1; have := haf_le tk.succ; omega
  let lk : Fin h := ⟨l.1 + ak, hak_lt⟩
  let cokFn : Fin p → Fin e × Fin h := fun t =>
    (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
      have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; omega⟩)
  let ck : Fin k → Fin e × Fin h := fun t => cokFn ⟨t.1, by omega⟩
  exact
    { toFun := fun z t =>
        if hlast : t.1 + 1 = k then
          have hbk_le : bk ≤ lk.1 := by
            have h1 := (hmono ⟨t.1, by omega⟩).2
            have h2 := hbf_le ⟨t.1, by omega⟩
            have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            have h3 := hap_pos ⟨t.1, by omega⟩
            rw [he] at h1 h3
            have h3' : 1 ≤ ak := h3
            have h1' : bk < bf ⟨t.1, by omega⟩ := h1
            have h2' : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := h2
            dsimp only [lk]; omega
          have hbt_gt : bk < bf ⟨t.1, by omega⟩ := by
            have h1 := (hmono ⟨t.1, by omega⟩).2
            have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            rwa [he] at h1
          let d := bf ⟨t.1, by omega⟩ - bk
          have hpt : (sh (sh i bk) d,
              (⟨lk.1 - bk - d, by have := lk.2; omega⟩ : Fin h)) = ck t :=
            Prod.ext ((hsh_add i bk d).trans (congrArg (sh i) (by dsimp [d]; omega)))
              (Fin.ext (by
                have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                  Fin.ext (by dsimp [tk]; omega)
                have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af he
                have h2' : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                have h3' : 1 ≤ ak := by rw [← hafe]; exact hap_pos ⟨t.1, by omega⟩
                change l.1 + ak - bk - (bf ⟨t.1, by omega⟩ - bk) =
                  l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                rw [hafe]; omega))
          (castInr hpt)
            (sgn nLast (fL_it (sh i bk) ⟨lk.1 - bk, by have := lk.2; omega⟩ d
              (by have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
                  have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                    Fin.ext (by dsimp [tk]; omega)
                  have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af he
                  dsimp [lk, d]; rw [← hafe]; omega) (z ⟨hbk_le⟩)))
        else 0
      map_add' := fun z₁ z₂ => funext fun t => by
        let fn (z : LMod i lk bk) : D.obj (Sum.inr (ck t)) :=
          if hlast : t.1 + 1 = k then
            have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
            have hbk_le : bk ≤ lk.1 := by
              have : 1 ≤ ak := hafe ▸ hap_pos ⟨t.1, by omega⟩
              have := hbf_le tk.castSucc; dsimp [lk, bk]; omega
            let d := bf ⟨t.1, by omega⟩ - bk
            have hsh_eq : sh (sh i bk) d = (ck t).1 :=
              (hsh_add i bk d).trans (congrArg (sh i) (by
                have hmt : bf (⟨t.1, by omega⟩ : Fin p).succ <
                    bf (⟨t.1, by omega⟩ : Fin p).castSucc := (hmono ⟨t.1, by omega⟩).2
                have hbe : bf (⟨t.1, by omega⟩ : Fin p).succ = bk := congrArg bf htk
                exact Nat.add_sub_of_le (le_of_lt (hbe ▸ hmt))))
            castInr (Prod.ext hsh_eq (Fin.ext (by
                have hb0 : bk ≤ bf ⟨t.1, by omega⟩ := by
                  have hmt : bf (⟨t.1, by omega⟩ : Fin p).succ <
                      bf (⟨t.1, by omega⟩ : Fin p).castSucc := (hmono ⟨t.1, by omega⟩).2
                  have hbe : bf (⟨t.1, by omega⟩ : Fin p).succ = bk := congrArg bf htk
                  exact le_of_lt (hbe ▸ hmt)
                change l.1 + ak - bk - (bf ⟨t.1, by omega⟩ - bk) =
                  l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                rw [hafe, Nat.sub_sub, Nat.add_sub_of_le hb0])))
              (sgn nLast (fL_it (sh i bk) ⟨lk.1 - bk, by omega⟩ d (by
                have h1 : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                have h2 : 1 ≤ ak := hafe ▸ hap_pos ⟨t.1, by omega⟩
                change bf ⟨t.1, by omega⟩ - bk ≤ l.1 + ak - bk; omega) (z ⟨hbk_le⟩)))
          else 0
        change fn (z₁ + z₂) = fn z₁ + fn z₂; dsimp only [fn]
        by_cases h1 : t.1 + 1 = k
        · rw [dif_pos h1, dif_pos h1, dif_pos h1]
          have hbk' : bk ≤ lk.1 := by
            have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            have h1 : bf tk.castSucc ≤ l.1 + 1 := hbf_le tk.castSucc
            have h2 : 1 ≤ ak := by
              change 1 ≤ af tk.castSucc; rw [← htk]; exact hap_pos ⟨t.1, by omega⟩
            exact le_trans h1 (Nat.add_le_add_left h2 l.1)
          let f0 := fL_it (sh i bk) ⟨lk.1 - bk, by omega⟩ (bf ⟨t.1, by omega⟩ - bk)
            (by have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                  Fin.ext (by dsimp [tk]; omega)
                have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
                rw [htk] at this; dsimp [lk, ak, bk]; omega)
          have hm1 : f0 ((z₁ + z₂) ⟨hbk'⟩) = f0 (z₁ ⟨hbk'⟩) + f0 (z₂ ⟨hbk'⟩) :=
            f0.map_add (z₁ ⟨hbk'⟩) (z₂ ⟨hbk'⟩)
          dsimp only [f0] at hm1
          rw [hm1, (sgn nLast).map_add, map_add]
        · rw [dif_neg h1, dif_neg h1, dif_neg h1, add_zero]
      map_smul' := fun c z => funext fun t => by
        let fn (z : LMod i lk bk) : D.obj (Sum.inr (ck t)) :=
          if hlast : t.1 + 1 = k then
            have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af htk
            have hbk_le : bk ≤ lk.1 := by
              have : 1 ≤ ak := hafe ▸ hap_pos ⟨t.1, by omega⟩
              have := hbf_le tk.castSucc; dsimp [lk, bk]; omega
            let d := bf ⟨t.1, by omega⟩ - bk
            have hsh_eq : sh (sh i bk) d = (ck t).1 :=
              (hsh_add i bk d).trans (congrArg (sh i) (by
                have hmt : bf (⟨t.1, by omega⟩ : Fin p).succ <
                    bf (⟨t.1, by omega⟩ : Fin p).castSucc := (hmono ⟨t.1, by omega⟩).2
                have hbe : bf (⟨t.1, by omega⟩ : Fin p).succ = bk := congrArg bf htk
                exact Nat.add_sub_of_le (le_of_lt (hbe ▸ hmt))))
            castInr (Prod.ext hsh_eq (Fin.ext (by
                have hb0 : bk ≤ bf ⟨t.1, by omega⟩ := by
                  have hmt : bf (⟨t.1, by omega⟩ : Fin p).succ <
                      bf (⟨t.1, by omega⟩ : Fin p).castSucc := (hmono ⟨t.1, by omega⟩).2
                  have hbe : bf (⟨t.1, by omega⟩ : Fin p).succ = bk := congrArg bf htk
                  exact le_of_lt (hbe ▸ hmt)
                change l.1 + ak - bk - (bf ⟨t.1, by omega⟩ - bk) =
                  l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                rw [hafe, Nat.sub_sub, Nat.add_sub_of_le hb0])))
              (sgn nLast (fL_it (sh i bk) ⟨lk.1 - bk, by omega⟩ d (by
                have h1 : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                have h2 : 1 ≤ ak := hafe ▸ hap_pos ⟨t.1, by omega⟩
                change bf ⟨t.1, by omega⟩ - bk ≤ l.1 + ak - bk; omega) (z ⟨hbk_le⟩)))
          else 0
        change fn (c • z) = c • fn z; dsimp only [fn]
        by_cases h1 : t.1 + 1 = k
        · rw [dif_pos h1, dif_pos h1]
          have hbk' : bk ≤ lk.1 := by
            have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
              Fin.ext (by dsimp [tk]; omega)
            have h1 : bf tk.castSucc ≤ l.1 + 1 := hbf_le tk.castSucc
            have h2 : 1 ≤ ak := by
              change 1 ≤ af tk.castSucc; rw [← htk]; exact hap_pos ⟨t.1, by omega⟩
            exact le_trans h1 (Nat.add_le_add_left h2 l.1)
          let f0 := fL_it (sh i bk) ⟨lk.1 - bk, by omega⟩ (bf ⟨t.1, by omega⟩ - bk)
            (by have htk : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                  Fin.ext (by dsimp [tk]; omega)
                have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
                rw [htk] at this; dsimp [lk, ak, bk]; omega)
          have hm1 : f0 ((c • z) ⟨hbk'⟩) = c • f0 (z ⟨hbk'⟩) := f0.map_smul c (z ⟨hbk'⟩)
          dsimp only [f0] at hm1
          rw [hm1, (sgn nLast).map_smul, map_smul]
        · rw [dif_neg h1, dif_neg h1, smul_zero] }

private lemma MeshTubeData.joinPi_symm_single {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h k₁ k₂ : ℕ} (D : MeshTubeData K A e h)
    (f₁ : Fin k₁ → Fin e ⊕ (Fin e × Fin h)) (f₂ : Fin k₂ → Fin e ⊕ (Fin e × Fin h)) :
    let _ := D.instAG; let _ := D.instModA
    (∀ (a₁ : Fin k₁) (v : D.obj (Fin.addCases f₁ f₂ (Fin.castAdd k₂ a₁))),
      (D.joinPi f₁ f₂).symm (Pi.single (Fin.castAdd k₂ a₁) v) =
        (Pi.single a₁ (D.castD (Fin.addCases_left a₁) v), 0)) ∧
    (∀ (a₂ : Fin k₂) (v : D.obj (Fin.addCases f₁ f₂ (Fin.natAdd k₁ a₂))),
      (D.joinPi f₁ f₂).symm (Pi.single (Fin.natAdd k₁ a₂) v) =
        (0, Pi.single a₂ (D.castD (Fin.addCases_right a₂) v))) := by
  classical
  let _ := D.instAG; let _ := D.instModA
  have hc0 : ∀ {x y} (q : x = y), D.castD q 0 = 0 := by rintro _ _ rfl; rfl
  have hcc : ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
      D.castD q2 (D.castD q1 u) = u := by rintro _ _ rfl q2 _; cases q2; rfl
  refine ⟨fun a₁ v => (D.joinPi f₁ f₂).injective ?_, fun a₂ v => (D.joinPi f₁ f₂).injective ?_⟩
  · rw [(D.joinPi f₁ f₂).apply_symm_apply]; ext c
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) c
    · symm
      change (if hc : i₁.1 < k₁ then
        D.castD _ (Pi.single (M := fun a => D.obj (f₁ a)) a₁ _ ⟨i₁.1, hc⟩) else _) = _
      rw [dif_pos i₁.2]
      by_cases h : i₁ = a₁
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; exact hcc _ _ v
      · have hne : Fin.castAdd k₂ i₁ ≠ Fin.castAdd k₂ a₁ :=
          fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
        rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne, hc0]
    · have hlt : ¬ k₁ + i₂.1 < k₁ := by omega
      have hne : Fin.natAdd k₁ i₂ ≠ Fin.castAdd k₂ a₁ := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      symm
      change (if hc : k₁ + i₂.1 < k₁ then _ else D.castD _ ((0 : ∀ b, D.obj (f₂ b)) _)) = _
      rw [dif_neg hlt, Pi.single_eq_of_ne hne, Pi.zero_apply, hc0]
  · rw [(D.joinPi f₁ f₂).apply_symm_apply]; ext c
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) c
    · have hne : Fin.castAdd k₂ i₁ ≠ Fin.natAdd k₁ a₂ := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      symm
      change (if hc : i₁.1 < k₁ then D.castD _ ((0 : ∀ a, D.obj (f₁ a)) _) else _) = _
      rw [dif_pos i₁.2, Pi.single_eq_of_ne hne, Pi.zero_apply, hc0]
    · have hlt : ¬ k₁ + i₂.1 < k₁ := by omega
      have hidx : (⟨k₁ + i₂.1 - k₁, by omega⟩ : Fin k₂) = i₂ := Fin.ext (by simp)
      symm
      change (if hc : k₁ + i₂.1 < k₁ then _
        else D.castD _ (Pi.single (M := fun b => D.obj (f₂ b)) a₂ _ ⟨k₁ + i₂.1 - k₁, by omega⟩)) = _
      rw [dif_neg hlt]
      by_cases h : i₂ = a₂
      · subst h; rw [Pi.single_eq_same]
        exact (show ∀ (j : Fin k₂) (hj : j = i₂) (q : f₂ j = Fin.addCases f₁ f₂ (Fin.natAdd k₁ i₂)),
            D.castD q (Pi.single (M := fun b => D.obj (f₂ b)) i₂
              (D.castD (Fin.addCases_right i₂) v) j) = v from by
          rintro _ rfl q; rw [Pi.single_eq_same]; exact hcc _ q v) _ hidx _
      · have hne : Fin.natAdd k₁ i₂ ≠ Fin.natAdd k₁ a₂ :=
          fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
        have hne' : (⟨k₁ + i₂.1 - k₁, by omega⟩ : Fin k₂) ≠ a₂ := fun e => h (hidx.symm.trans e)
        rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hne, hc0]

private def finLastCasesLM {A : Type u} [Ring A] {k : ℕ} {M : Type u}
    [AddCommGroup M] [Module A M] {N : Fin (k + 1) → Type u}
    [∀ t, AddCommGroup (N t)] [∀ t, Module A (N t)]
    (fLast : M →ₗ[A] N (Fin.last k))
    (fInit : M →ₗ[A] ∀ s : Fin k, N s.castSucc) :
    M →ₗ[A] ∀ t : Fin (k + 1), N t where
  toFun q := Fin.lastCases (motive := N) (fLast q) (fInit q)
  map_add' q₁ q₂ := funext fun t => Fin.lastCases
    (by simp only [Pi.add_apply, Fin.lastCases_last, map_add])
    (fun s => by simp only [Pi.add_apply, Fin.lastCases_castSucc, map_add]) t
  map_smul' c q := funext fun t => Fin.lastCases
    (by simp only [Pi.smul_apply, Fin.lastCases_last, map_smul, RingHom.id_apply])
    (fun s => by simp only [Pi.smul_apply, Fin.lastCases_castSucc, map_smul, RingHom.id_apply]) t

private lemma finLastCasesLM_last {A : Type u} [Ring A] {k : ℕ} {M : Type u}
    [AddCommGroup M] [Module A M] {N : Fin (k + 1) → Type u}
    [∀ t, AddCommGroup (N t)] [∀ t, Module A (N t)]
    (fLast : M →ₗ[A] N (Fin.last k)) (fInit : M →ₗ[A] ∀ s : Fin k, N s.castSucc) (q : M) :
    finLastCasesLM fLast fInit q (Fin.last k) = fLast q :=
  Fin.lastCases_last

private lemma finLastCasesLM_castSucc {A : Type u} [Ring A] {k : ℕ} {M : Type u}
    [AddCommGroup M] [Module A M] {N : Fin (k + 1) → Type u}
    [∀ t, AddCommGroup (N t)] [∀ t, Module A (N t)]
    (fLast : M →ₗ[A] N (Fin.last k)) (fInit : M →ₗ[A] ∀ s : Fin k, N s.castSucc)
    (q : M) (s : Fin k) :
    finLastCasesLM fLast fInit q s.castSucc = fInit q s :=
  Fin.lastCases_castSucc s

private lemma MeshTubeData.joinPi3_symm {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h m₀ kL kp : ℕ} (D : MeshTubeData K A e h)
    {M : Type u} [AddCommGroup M] [Module A M]
    (mid₀ : Fin m₀ → Fin e ⊕ (Fin e × Fin h))
    (ixL : Fin kL → Fin e ⊕ (Fin e × Fin h))
    (pmp : Fin kp → Fin e)
    (eL : let _ := D.instAG; let _ := D.instModA
      M ≃ₗ[A] ∀ a : Fin kL, D.obj (ixL a)) :
    let _ := D.instAG; let _ := D.instModA
    let ixP : Fin kp → Fin e ⊕ (Fin e × Fin h) := fun a => Sum.inl (pmp a)
    let ixLP : Fin (kL + kp) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
    let mid₁ : Fin (m₀ + (kL + kp)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixLP
    let eM₁ : ((∀ a, D.obj (mid₀ a)) × M × (∀ a, D.obj (Sum.inl (pmp a)))) ≃ₗ[A]
        ∀ a, D.obj (mid₁ a) :=
      ((LinearEquiv.refl A _).prodCongr
        ((eL.prodCongr (LinearEquiv.refl A _)).trans (D.joinPi ixL ixP))).trans
        (D.joinPi mid₀ ixLP)
    (∀ (a : Fin m₀) (u : D.obj (mid₀ a)),
      eM₁.symm (Pi.single (Fin.castAdd (kL + kp) a)
        (D.castD (show mid₀ a = mid₁ (Fin.castAdd (kL + kp) a) from
          (show mid₁ (Fin.castAdd (kL + kp) a) = mid₀ a from
            Fin.addCases_left a).symm) u)) =
      (Pi.single a u, 0, 0)) ∧
    (∀ (aL : Fin kL) (u : D.obj (ixL aL)),
      eM₁.symm (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL))
        (D.castD (show ixL aL = mid₁ (Fin.natAdd m₀ (Fin.castAdd kp aL)) from
          ((show mid₁ (Fin.natAdd m₀ (Fin.castAdd kp aL)) = ixLP (Fin.castAdd kp aL) from
            Fin.addCases_right (Fin.castAdd kp aL)).trans
            (Fin.addCases_left aL)).symm) u)) =
      (0, eL.symm (Pi.single aL u), 0)) := by
  intro _ _ ixP ixLP mid₁ eM₁
  let _ := D.instAG; let _ := D.instModA
  refine ⟨fun a u => ?_, fun aL u => ?_⟩
  · have hq : mid₁ (Fin.castAdd (kL + kp) a) = mid₀ a := Fin.addCases_left a
    dsimp only [eM₁, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply]
    rw [(D.joinPi_symm_single mid₀ ixLP).1 a, map_zero]
    refine Prod.ext (congrArg (Pi.single a) ?_) (Prod.ext (map_zero eL.symm) rfl)
    exact (show ∀ {x y} (p1 : x = y) (p2 : y = x) (w : D.obj y),
        D.castD p1 (D.castD p2 w) = w from by
      rintro _ _ rfl p2 _; cases p2; rfl) hq hq.symm u
  · have hq1 : mid₁ (Fin.natAdd m₀ (Fin.castAdd kp aL)) = ixLP (Fin.castAdd kp aL) :=
      Fin.addCases_right (Fin.castAdd kp aL)
    have hq2 : ixLP (Fin.castAdd kp aL) = ixL aL := Fin.addCases_left aL
    dsimp only [eM₁, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply]
    rw [(D.joinPi_symm_single mid₀ ixLP).2 (Fin.castAdd kp aL),
      (D.joinPi_symm_single ixL ixP).1 aL]
    refine Prod.ext rfl (Prod.ext (congrArg eL.symm (congrArg (Pi.single aL) ?_)) rfl)
    exact (show ∀ {x y z} (p1 : x = y) (p2 : y = z) (p3 : z = x) (w : D.obj z),
        D.castD p2 (D.castD p1 (D.castD p3 w)) = w from by
      rintro _ _ _ rfl rfl p3 _; cases p3; rfl) hq1 hq2 (hq1.trans hq2).symm u

private lemma MeshTubeData.mkLeftApprox_nb {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    {k m₀ kL kp : ℕ} {mid₀ : Fin m₀ → Fin e ⊕ (Fin e × Fin h)}
    {ixL : Fin kL → Fin e ⊕ (Fin e × Fin h)} {pmp : Fin kp → Fin e}
    {ck1 : Fin (k + 1) → Fin e × Fin h} {LType : Type u}
    [AddCommGroup LType] [Module A LType] :
    let _ := D.instAG; let _ := D.instModA
    let ixP : Fin kp → Fin e ⊕ (Fin e × Fin h) := fun a => Sum.inl (pmp a)
    let ixLP : Fin (kL + kp) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
    let mid₁ : Fin (m₀ + (kL + kp)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixLP
    ∀ (eL : LType ≃ₗ[A] ∀ c : Fin kL, D.obj (ixL c))
      (qL' : LType →ₗ[A] D.obj (Sum.inr (ck1 (Fin.last k))))
      (qP' : (∀ a, D.obj (ixP a)) →ₗ[A] D.obj (Sum.inr (ck1 (Fin.last k))))
      (πM₀ : (∀ a, D.obj (mid₀ a)) →ₗ[A] ∀ s : Fin k, D.obj (Sum.inr (ck1 s.castSucc)))
      (liftL : LType →ₗ[A] ∀ s : Fin k, D.obj (Sum.inr (ck1 s.castSucc))),
      ∀ (eM₁ : ((∀ a, D.obj (mid₀ a)) × LType × (∀ a, D.obj (ixP a))) ≃ₗ[A] ∀ a, D.obj (mid₁ a))
        (πM₁ : (∀ a, D.obj (mid₁ a)) →ₗ[A] ∀ t : Fin (k + 1), D.obj (Sum.inr (ck1 t))),
      (∀ (a₀ : Fin m₀) v, eM₁.symm (Pi.single (Fin.castAdd (kL + kp) a₀) v) =
        (Pi.single a₀ (D.castD (Fin.addCases_left a₀) v), 0, 0)) →
      (∀ (aL : Fin kL) (u : D.obj (ixL aL)),
        eM₁.symm (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL))
          (D.castD ((Fin.addCases_right (motive := fun _ => Fin e ⊕ (Fin e × Fin h))
            (Fin.castAdd kp aL)).trans
            (Fin.addCases_left (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) aL)).symm u)) =
        (0, eL.symm (Pi.single aL u), 0)) →
      (∀ q, πM₁ (eM₁ q) (Fin.last k) = qL' q.2.1 + qP' q.2.2) →
      (∀ q (s : Fin k), πM₁ (eM₁ q) s.castSucc = πM₀ q.1 s + liftL q.2.1 s) →
      (∀ (a₀ : Fin m₀) (s : Fin k),
        ¬ Function.Bijective ((LinearMap.proj s).comp
          (πM₀.comp (LinearMap.single A (fun a' => D.obj (mid₀ a')) a₀)))) →
      (∀ (aL : Fin kL), ¬ Function.Bijective (fun u : D.obj (ixL aL) =>
        qL' (eL.symm (Pi.single aL u)))) →
      (∀ (aL : Fin kL) (s : Fin k), ¬ Function.Bijective (fun u : D.obj (ixL aL) =>
        liftL (eL.symm (Pi.single aL u)) s)) →
      ∀ (a : Fin (m₀ + (kL + kp))) (t : Fin (k + 1)),
        ¬ Function.Bijective ((LinearMap.proj t).comp
          (πM₁.comp (LinearMap.single A (fun a' => D.obj (mid₁ a')) a))) := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  dsimp only
  intro eL qL' qP' πM₀ liftL eM₁ πM₁ heM_l heM_L hπ_last hπ_init hnb₀ hnbL_last hnbL_init a t
  let ixP : Fin kp → Fin e ⊕ (Fin e × Fin h) := fun c => Sum.inl (pmp c)
  let ixLP : Fin (kL + kp) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
  let mid₁ : Fin (m₀ + (kL + kp)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixLP
  have hπ_last' : ∀ m, πM₁ m (Fin.last k) = qL' (eM₁.symm m).2.1 + qP' (eM₁.symm m).2.2 :=
    fun m => by simpa only [eM₁.apply_symm_apply] using hπ_last (eM₁.symm m)
  have hπ_init' : ∀ m (s : Fin k), πM₁ m s.castSucc =
      πM₀ (eM₁.symm m).1 s + liftL (eM₁.symm m).2.1 s :=
    fun m s => by simpa only [eM₁.apply_symm_apply] using hπ_init (eM₁.symm m) s
  have hcd_inv : ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
      D.castD q2 (D.castD q1 u) = u := by rintro _ _ rfl q2 _; cases q2; rfl
  have hcd_bij : ∀ {x y} (q : x = y), Function.Bijective (D.castD q) :=
    fun q => ⟨fun u₁ u₂ hu => by simpa only [hcd_inv q q.symm] using congrArg (D.castD q.symm) hu,
      fun v => ⟨D.castD q.symm v, hcd_inv q.symm q v⟩⟩
  refine Fin.addCases (fun a₀ => ?_) (Fin.addCases (fun aL => ?_) (fun aP => ?_)) a
  · have hq0 : mid₁ (Fin.castAdd (kL + kp) a₀) = mid₀ a₀ := Fin.addCases_left a₀
    refine Fin.lastCases ?_ (fun s => ?_) t
    · intro hbij
      rcases (D.splitLocal (Sum.inr (ck1 (Fin.last k)))).1.exists_pair_ne with ⟨f₁, f₂, hne⟩
      refine hne (LinearMap.ext fun z => ?_)
      rcases hbij.2 z with ⟨v, hv⟩
      have h0 : z = 0 := by
        rw [← hv]; change πM₁ (Pi.single _ v) (Fin.last k) = 0
        rw [hπ_last', heM_l a₀ v, qL'.map_zero, qP'.map_zero, add_zero]
      rw [h0, map_zero, map_zero]
    · intro hbij; apply hnb₀ a₀ s
      have hc := hbij.comp (hcd_bij hq0.symm)
      have hval : ∀ x, πM₁ (Pi.single (Fin.castAdd (kL + kp) a₀) (D.castD hq0.symm x))
          s.castSucc = πM₀ (Pi.single a₀ x) s := fun x => by
        rw [hπ_init', heM_l a₀, hcd_inv hq0.symm hq0, liftL.map_zero, Pi.zero_apply, add_zero]
      exact ⟨fun x y hxy => hc.1 (by
          exact ((hval x).trans hxy).trans (hval y).symm),
        fun z => by rcases hc.2 z with ⟨x, hx⟩; exact ⟨x, (hval x).symm.trans hx⟩⟩
  · have hq12 : mid₁ (Fin.natAdd m₀ (Fin.castAdd kp aL)) = ixL aL :=
      (Fin.addCases_right (Fin.castAdd kp aL)).trans (Fin.addCases_left aL)
    have hc0 := hcd_bij hq12.symm
    refine Fin.lastCases ?_ (fun s => ?_) t
    · intro hbij; apply hnbL_last aL
      have hc := hbij.comp hc0
      have hval : ∀ u, πM₁ (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL)) (D.castD hq12.symm u))
          (Fin.last k) = qL' (eL.symm (Pi.single aL u)) := fun u => by
        rw [hπ_last', heM_L aL u, qP'.map_zero, add_zero]
      exact ⟨fun x y hxy => hc.1 (by
          exact ((hval x).trans hxy).trans (hval y).symm),
        fun z => by rcases hc.2 z with ⟨u, hu⟩; exact ⟨u, (hval u).symm.trans hu⟩⟩
    · intro hbij; apply hnbL_init aL s
      have hc := hbij.comp hc0
      have hval : ∀ u, πM₁ (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL)) (D.castD hq12.symm u))
          s.castSucc = liftL (eL.symm (Pi.single aL u)) s := fun u => by
        rw [hπ_init', heM_L aL u, πM₀.map_zero, Pi.zero_apply, zero_add]
      exact ⟨fun x y hxy => hc.1 (by
          exact ((hval x).trans hxy).trans (hval y).symm),
        fun z => by rcases hc.2 z with ⟨u, hu⟩; exact ⟨u, (hval u).symm.trans hu⟩⟩
  · exact D.not_bij_helpers.2.2.1 (by simp) _

private lemma plift_single_bijective {A W Z : Type u} [Ring A]
    [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z] {P : Prop} {kL : ℕ}
    {ixL : Fin kL → Type u} [∀ a, AddCommGroup (ixL a)] [∀ a, Module A (ixL a)]
    (eL : (PLift P → W) ≃ₗ[A] ∀ a : Fin kL, ixL a) (f : (PLift P → W) →ₗ[A] Z)
    (hP : P) (aL : Fin kL) [Subsingleton (Fin kL)]
    (hbij : Function.Bijective ((f.comp eL.symm.toLinearMap).comp (LinearMap.single A ixL aL))) :
    Function.Bijective (fun w : W => f (fun _ => w)) := by
  have hsing : ∀ w : W, eL.symm (Pi.single aL (eL (fun _ => w) aL)) = fun _ => w := fun w =>
    eL.injective (by
      rw [eL.apply_symm_apply]; ext a'; rw [Subsingleton.elim a' aL, Pi.single_eq_same])
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h1 : eL (fun _ => x) aL = eL (fun _ => y) aL := hbij.1 (by
      dsimp only [LinearMap.comp_apply, LinearMap.single_apply, LinearEquiv.coe_toLinearMap]
      rw [hsing x, hsing y]; exact hxy)
    exact congrFun ((hsing x).symm.trans
      ((congrArg (fun v => eL.symm (Pi.single aL v)) h1).trans (hsing y))) ⟨hP⟩
  · rcases hbij.2 z with ⟨u, hu⟩
    refine ⟨eL.symm (Pi.single aL u) ⟨hP⟩, ?_⟩
    have he : (fun _ : PLift P => eL.symm (Pi.single aL u) ⟨hP⟩) = eL.symm (Pi.single aL u) :=
      funext fun _ => rfl
    dsimp only; rw [he]; exact hu

private lemma MeshTubeData.mkLeftApprox_nb_step {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hnot_bij_ne : ∀ {x y : Fin e ⊕ (Fin e × Fin h)}, x ≠ y →
      let _ := D.instAG x; let _ := D.instModA x; let _ := D.instAG y; let _ := D.instModA y
      ∀ f : D.obj x →ₗ[A] D.obj y, ¬ Function.Bijective f)
    {k m₀ kL kp : ℕ} (i : Fin e) (lk : Fin h) (bk : ℕ)
    {mid₀ : Fin m₀ → Fin e ⊕ (Fin e × Fin h)}
    {ixL : Fin kL → Fin e ⊕ (Fin e × Fin h)}
    (hsubL : Subsingleton (Fin kL))
    (hixL : ∀ a : Fin kL, ∃ _ : bk ≤ lk.1,
      ixL a = Sum.inr (⟨(i.1 + bk) % e, Nat.mod_lt _ D.he⟩,
        ⟨lk.1 - bk, Nat.lt_of_le_of_lt (Nat.sub_le _ _) lk.2⟩))
    {pmp : Fin kp → Fin e} {ck1 : Fin (k + 1) → Fin e × Fin h}
    (hne_last : ∀ _ : bk ≤ lk.1,
      (Sum.inr (⟨(i.1 + bk) % e, Nat.mod_lt _ D.he⟩,
        ⟨lk.1 - bk, Nat.lt_of_le_of_lt (Nat.sub_le _ _) lk.2⟩) :
        Fin e ⊕ (Fin e × Fin h)) ≠ Sum.inr (ck1 (Fin.last k))) :
    let _ := D.instAG; let _ := D.instModA
    let uL : Fin e ⊕ (Fin e × Fin h) :=
      Sum.inr (⟨(i.1 + bk) % e, Nat.mod_lt _ D.he⟩,
        ⟨lk.1 - bk, Nat.lt_of_le_of_lt (Nat.sub_le _ _) lk.2⟩)
    let LType := ∀ _ : PLift (bk ≤ lk.1), D.obj uL
    let ixP : Fin kp → Fin e ⊕ (Fin e × Fin h) := fun a => Sum.inl (pmp a)
    let ixLP : Fin (kL + kp) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
    let mid₁ : Fin (m₀ + (kL + kp)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixLP
    ∀ (eL : LType ≃ₗ[A] ∀ c : Fin kL, D.obj (ixL c))
      (qL' : LType →ₗ[A] D.obj (Sum.inr (ck1 (Fin.last k))))
      (qP' : (∀ a, D.obj (ixP a)) →ₗ[A] D.obj (Sum.inr (ck1 (Fin.last k))))
      (πM₀ : (∀ a, D.obj (mid₀ a)) →ₗ[A] ∀ s : Fin k, D.obj (Sum.inr (ck1 s.castSucc)))
      (liftL : LType →ₗ[A] ∀ s : Fin k, D.obj (Sum.inr (ck1 s.castSucc)))
      (eM₁ : ((∀ a, D.obj (mid₀ a)) × LType × (∀ a, D.obj (ixP a))) ≃ₗ[A] ∀ a, D.obj (mid₁ a))
      (πM₁ : (∀ a, D.obj (mid₁ a)) →ₗ[A] ∀ t : Fin (k + 1), D.obj (Sum.inr (ck1 t))),
      (∀ (a₀ : Fin m₀) (u : D.obj (mid₀ a₀)),
        eM₁.symm (Pi.single (Fin.castAdd (kL + kp) a₀)
          (D.castD (Fin.addCases_left
            (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) a₀).symm u)) =
        (Pi.single a₀ u, 0, 0)) →
      (∀ (aL : Fin kL) (u : D.obj (ixL aL)),
        eM₁.symm (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL))
          (D.castD ((Fin.addCases_right (motive := fun _ => Fin e ⊕ (Fin e × Fin h))
            (Fin.castAdd kp aL)).trans
            (Fin.addCases_left (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) aL)).symm u)) =
        (0, eL.symm (Pi.single aL u), 0)) →
      (∀ q, πM₁ (eM₁ q) (Fin.last k) = qL' q.2.1 + qP' q.2.2) →
      (∀ q (s : Fin k), πM₁ (eM₁ q) s.castSucc = πM₀ q.1 s + liftL q.2.1 s) →
      (∀ (a : Fin m₀) (s : Fin k),
        ¬ Function.Bijective (((LinearMap.proj s).comp πM₀).comp (LinearMap.single A _ a))) →
      (∀ (_ : bk ≤ lk.1) (s : Fin k),
        ¬ Function.Bijective fun w : D.obj uL => liftL (fun _ => w) s) →
      ∀ (a : Fin (m₀ + (kL + kp))) (t : Fin (k + 1)),
        ¬ Function.Bijective (((LinearMap.proj t).comp πM₁).comp (LinearMap.single A _ a)) := by
  let _ := D.instAG; let _ := D.instModA; let _ := hsubL
  intro _ _ uL LType ixP ixLP mid₁ eL qL' qP' πM₀ liftL eM₁ πM₁
    heM_1 heM_2 hpm_last hpm_cs hnb₀ hlift_nb
  have hcc : ∀ {x y} (hxy : x = y) (z : D.obj x),
      D.castD hxy.symm (D.castD hxy z) = z := by rintro _ _ rfl _; rfl
  have heM_1' : ∀ (a₀ : Fin m₀) v, eM₁.symm (Pi.single (Fin.castAdd (kL + kp) a₀) v) =
      (Pi.single a₀ (D.castD (Fin.addCases_left a₀) v), 0, 0) := fun a₀ v => by
    have h0 := heM_1 a₀ (D.castD (Fin.addCases_left
      (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) a₀) v)
    rwa [hcc] at h0
  exact D.mkLeftApprox_nb
    eL qL' qP' πM₀ liftL eM₁ πM₁ heM_1' heM_2 hpm_last hpm_cs hnb₀
    (fun aL hbij => by
      have hL_ok : bk ≤ lk.1 := (hixL aL).choose
      let ιc : D.obj uL →ₗ[A] LType :=
        { toFun := fun w _ => w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact hnot_bij_ne (hne_last hL_ok) (qL'.comp ιc)
        (plift_single_bijective eL qL' hL_ok aL hbij))
    (fun aL s hbij => by
      have hL_ok : bk ≤ lk.1 := (hixL aL).choose
      let φs : LType →ₗ[A] D.obj (Sum.inr (ck1 s.castSucc)) :=
        (LinearMap.proj (R := A) s).comp liftL
      exact hlift_nb hL_ok s (plift_single_bijective eL φs hL_ok aL hbij))

private lemma MeshTubeData.mkLeftApprox_pref {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h p : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0)
    (S : Finset (Fin e × Fin h)) (i : Fin e) (l : Fin h)
    (af bf : Fin (p + 1) → ℕ) (haf0 : af 0 = 0)
    (hmono : ∀ t : Fin p, af t.castSucc < af t.succ ∧ bf t.succ < bf t.castSucc)
    (hcov : ∀ t : Fin (p + 1), tubeCovered e h D.he S (i, l) (af t) (bf t))
    (huncov : ∀ t : Fin p, ∀ a, af t.castSucc ≤ a → a < af t.succ →
      ∀ b < bf t.castSucc, ¬ tubeCovered e h D.he S (i, l) a b)
    (hap_pos : ∀ t : Fin p, 1 ≤ af t.succ) (haf_le : ∀ t : Fin (p + 1), af t ≤ h - l.1)
    (hbp_pos : ∀ t : Fin p, 1 ≤ bf t.castSucc) (hbf_le : ∀ t : Fin (p + 1), bf t ≤ l.1 + 1) :
    let _ := D.instAG; let _ := D.instModA
    let sh : Fin e → ℕ → Fin e := fun j k => ⟨(j.1 + k) % e, Nat.mod_lt _ D.he⟩
    let cokFn : Fin p → Fin e × Fin h := fun t =>
      (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
        have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; have := hbf_le t.castSucc
        omega⟩)
    let RMod (j : Fin e) (r : Fin h) (a : ℕ) : Type u :=
      ∀ hR : PLift (r.1 + a < h), D.obj (Sum.inr (j, ⟨r.1 + a, hR.1⟩))
    let mkPiR := D.mkPiR i l af bf hap_pos haf_le hbp_pos hbf_le
    ∀ (k : ℕ) (hk : k ≤ p),
      let ak := af ⟨k, by omega⟩
      let ck : Fin k → Fin e × Fin h := fun t => cokFn ⟨t.1, by omega⟩
      let ιR : D.obj (Sum.inr (i, l)) →ₗ[A] RMod i l ak :=
        { toFun := fun x hR => D.fR_it i l ak hR.1 x
          map_add' := fun x₁ x₂ => funext fun hR => (D.fR_it i l ak hR.1).map_add x₁ x₂
          map_smul' := fun r x => funext fun hR => (D.fR_it i l ak hR.1).map_smul r x }
      ∃ (m : ℕ) (mid : Fin m → Fin e ⊕ (Fin e × Fin h)) (negLast : Bool)
        (ιM : D.obj (Sum.inr (i, l)) →ₗ[A] ∀ a : Fin m, D.obj (mid a))
        (πM : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] ∀ t : Fin k, D.obj (Sum.inr (ck t))),
        let πR : RMod i l ak →ₗ[A] ∀ t : Fin k, D.obj (Sum.inr (ck t)) := mkPiR k hk negLast
        (∀ a, inTubeCluster S (mid a)) ∧
        (∀ c, ∃ vm vr, πM vm + πR vr = c) ∧
        (∀ x, πM (ιM x) + πR (ιR x) = 0) ∧
        (∀ vm vr, πM vm + πR vr = 0 → ∃ x, ιM x = vm ∧ ιR x = vr) ∧
        (∀ y, inTubeCluster S y → ∀ g : D.obj (Sum.inr (i, l)) →ₗ[A] D.obj y,
          ∃ (αM : (∀ a, D.obj (mid a)) →ₗ[A] D.obj y) (αR : RMod i l ak →ₗ[A] D.obj y),
            ∀ x, αM (ιM x) + αR (ιR x) = g x) ∧
        (∀ (a : Fin m) (t : Fin k),
          ¬ Function.Bijective ((LinearMap.proj t).comp
            (πM.comp (LinearMap.single A (fun a' => D.obj (mid a')) a)))) := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun j k => ⟨(j.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ j : Fin e, sh j 0 = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  have hsh_add : ∀ (j : Fin e) a b, sh (sh j a) b = sh j (a + b) := fun j a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, _, _⟩
  let joinPi {k₁ k₂ : ℕ} := D.joinPi (k₁ := k₁) (k₂ := k₂)
  have packProp := D.packProp
  let fR_it := D.fR_it; let fL_it := D.fL_it
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  rcases D.fL_helpers with ⟨hfR_nb, hfL_nb, hfL_add⟩
  have hfR_add : ∀ (j : Fin e) (r : Fin h) (d₁ d₂ : ℕ) (hd : r.1 + (d₁ + d₂) < h)
      (x : D.obj (Sum.inr (j, r))),
      fR_it j r (d₁ + d₂) hd x =
        castInr (u := (j, ⟨r.1 + d₁ + d₂, by omega⟩)) (v := (j, ⟨r.1 + (d₁ + d₂), hd⟩))
          (Prod.ext rfl (Fin.ext (add_assoc r.1 d₁ d₂)))
          (fR_it j ⟨r.1 + d₁, by omega⟩ d₂ (by dsimp only; omega) (fR_it j r d₁ (by omega) x)) := by
    intro j r d₁ d₂; induction d₂ with
    | zero =>
      intro hd x
      exact (show ∀ (m₁ m₂ : ℕ) (_ : m₁ = m₂) (r₁ : r.1 + m₁ < h) (r₂ : r.1 + m₂ < h)
          (q : (j, (⟨r.1 + m₂, r₂⟩ : Fin h)) = (j, ⟨r.1 + m₁, r₁⟩)),
          fR_it j r m₁ r₁ x = castInr q (fR_it j r m₂ r₂ x) from by
        rintro _ _ rfl _ _ q; cases q; rfl) (d₁ + 0) d₁ (add_zero d₁) hd _ _
    | succ d₂ ih =>
      intro hd x
      have h1 : fR_it j r (d₁ + (d₂ + 1)) hd x =
          D.fR j ⟨r.1 + (d₁ + d₂), by omega⟩ ⟨r.1 + (d₁ + (d₂ + 1)), hd⟩ (by dsimp; omega)
            (fR_it j r (d₁ + d₂) (by omega) x) := rfl
      rw [h1, ih (by omega) x]
      exact (show ∀ (u₁ u₂ v₁ v₂ : Fin h) (_ : u₁ = u₂) (_ : v₁ = v₂)
          (p1 : v₁.1 = u₁.1 + 1) (p2 : v₂.1 = u₂.1 + 1)
          (q1 : (j, u₁) = (j, u₂)) (q2 : (j, v₁) = (j, v₂)) (z : D.obj (Sum.inr (j, u₁))),
          D.fR j u₂ v₂ p2 (castInr q1 z) = castInr q2 (D.fR j u₁ v₁ p1 z) from by
        rintro _ _ _ _ rfl rfl _ _ q1 q2 _; cases q1; cases q2; rfl)
        ⟨r.1 + d₁ + d₂, _⟩ ⟨r.1 + (d₁ + d₂), _⟩ ⟨r.1 + d₁ + (d₂ + 1), _⟩
        ⟨r.1 + (d₁ + (d₂ + 1)), hd⟩ (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        _ _ _ _ _
  let rInt (j : Fin e) (r : Fin h) (da db : ℕ) (y : Fin e ⊕ (Fin e × Fin h)) : Prop :=
    ∀ a' < da, ∀ b' < db, (a' ≠ 0 ∨ b' ≠ 0) → b' ≤ r.1 + a' →
      ∀ hlt : r.1 + a' - b' < h, y ≠ Sum.inr (sh j b', ⟨r.1 + a' - b', hlt⟩)
  let RMod (j : Fin e) (r : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (r.1 + a < h), D.obj (Sum.inr (j, ⟨r.1 + a, hR.1⟩))
  let LMod (j : Fin e) (r : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ r.1), D.obj (Sum.inr (sh j b, ⟨r.1 - b, by have := r.2; omega⟩))
  have hrect := D.mkRect hinj
  let cokFn : Fin p → Fin e × Fin h := fun t =>
    (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
      have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; have := hbf_le t.castSucc
      omega⟩)
  let mkPiR := D.mkPiR i l af bf hap_pos haf_le hbp_pos hbf_le
  dsimp only
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨0, Fin.elim0, false, 0, 0, fun a => Fin.elim0 a,
      fun c => ⟨0, 0, funext fun t => Fin.elim0 t⟩,
      fun _ => funext fun t => Fin.elim0 t,
      fun vm vr _ =>
        have h0lt : l.1 + af 0 < h := by rw [haf0]; exact l.2
        have hp0 : (i, (⟨l.1 + af 0, h0lt⟩ : Fin h)) = (i, l) :=
          Prod.ext rfl (Fin.ext (by dsimp only; rw [haf0, add_zero]))
        ⟨castInr hp0 (vr ⟨h0lt⟩), funext fun a => Fin.elim0 a, funext fun ⟨hR⟩ =>
          (show ∀ (d : ℕ) (hd : d = 0) (v' : RMod i l d) (q1 q2 : l.1 + d < h)
              (qp : (i, (⟨l.1 + d, q1⟩ : Fin h)) = (i, l)),
              fR_it i l d q2 (castInr qp (v' ⟨q1⟩)) = v' ⟨q2⟩ from by
            rintro _ rfl _ _ _ qp; cases qp; rfl) (af 0) haf0 vr h0lt hR hp0⟩,
      fun y _ g =>
        have h0lt : l.1 + af 0 < h := by rw [haf0]; exact l.2
        have hp0 : (i, (⟨l.1 + af 0, h0lt⟩ : Fin h)) = (i, l) :=
          Prod.ext rfl (Fin.ext (by dsimp; rw [haf0, add_zero]))
        ⟨0, (g.comp (castInr hp0).toLinearMap).comp
          (LinearMap.proj (R := A) (PLift.up h0lt)),
        fun x => by
          simp only [LinearMap.zero_apply, zero_add]
          exact congrArg g ((show ∀ (d : ℕ) (hd : d = 0) (q1 : l.1 + d < h)
              (q2 : (i, (⟨l.1 + d, q1⟩ : Fin h)) = (i, l)),
              castInr q2 (fR_it i l d q1 x) = x from by
            rintro _ rfl _ q2; cases q2; rfl) (af 0) haf0 h0lt hp0)⟩,
      fun a => Fin.elim0 a⟩
  | succ k ihk =>
    intro hk
    rcases ihk (by omega) with
      ⟨m₀, mid₀, nLast, ιM₀, πM₀, hcl₀, hs₀, hc₀, hx₀, hl₀, hnb₀⟩
    let tk : Fin p := ⟨k, hk⟩
    let ak := af tk.castSucc
    let ak1 := af tk.succ
    let bk := bf tk.castSucc
    have hak_lt : l.1 + ak < h := by
      have := (hmono tk).1; have := haf_le tk.succ; omega
    let lk : Fin h := ⟨l.1 + ak, hak_lt⟩
    have hda : 1 ≤ ak1 - ak := by have := (hmono tk).1; omega
    have hbk1 : 1 ≤ bk := hbp_pos tk
    have hbk2 : bk ≤ lk.1 + 1 := by have := hbf_le tk.castSucc; dsimp [lk]; omega
    rcases hrect (ak1 - ak) i lk bk hda (by have := haf_le tk.succ; dsimp [lk]; omega)
      hbk1 hbk2 with ⟨kp, pmp, nR', nL', ιP', πP', hs', hc', hx', hl'⟩
    -- `LMod i lk bk` is in `inTubeCluster S` because `tubeCovered S (i, l) ak bk`.
    rcases packProp (bk ≤ lk.1)
      (fun _ => Sum.inr (sh i bk, ⟨lk.1 - bk, by have := lk.2; omega⟩))
      with ⟨kL, ixL, hsubL, hixL, ⟨eL⟩⟩
    have hclL : ∀ a : Fin kL, inTubeCluster S (ixL a) := fun a => by
      rcases hixL a with ⟨hL, hixa⟩; rw [hixa]
      rcases hcov tk.castSucc with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
      · exfalso; dsimp only at ha; omega
      · exfalso; dsimp only at hb; dsimp only [lk] at hL
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · have hak0 : ak = 0 := haf0
          omega
        · have hm1 := (hmono ⟨k - 1, by omega⟩).2
          have hb1 := hbf_le ⟨k - 1, by omega⟩
          have heq : (⟨k - 1, by omega⟩ : Fin p).succ = tk.castSucc :=
            Fin.ext (by dsimp [tk]; omega)
          rw [heq] at hm1
          have hm1' : bk < bf ⟨k - 1, by omega⟩ := hm1
          have hb1' : bf ⟨k - 1, by omega⟩ ≤ l.1 + 1 := hb1
          omega
      · exact hm
    -- Lift `πR₀ : W(i, lk) → C_k` through `jL : W(i, lk) → LMod i lk bk`.
    let ck : Fin k → Fin e × Fin h := fun t => cokFn ⟨t.1, by omega⟩
    let ck1 : Fin (k + 1) → Fin e × Fin h := fun t => cokFn ⟨t.1, by omega⟩
    let liftL : LMod i lk bk →ₗ[A] ∀ t : Fin k, D.obj (Sum.inr (ck t)) :=
      D.mkLiftL i l af bf hmono hap_pos haf_le hbp_pos hbf_le k hk nLast
    have hlift_nb : ∀ (hL : bk ≤ lk.1) (t : Fin k),
        ¬ Function.Bijective ((LinearMap.proj t).comp (liftL.comp
          { toFun := fun w _ => w, map_add' := fun _ _ => rfl,
            map_smul' := fun _ _ => rfl })) := fun hL t hbij => by
      by_cases hlast : t.1 + 1 = k
      · have hbt_gt : bk < bf ⟨t.1, by omega⟩ := by
          have h1 := (hmono ⟨t.1, by omega⟩).2
          have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
            Fin.ext (by dsimp [tk]; omega)
          rwa [he] at h1
        have hd1 : 1 ≤ bf ⟨t.1, by omega⟩ - bk := by omega
        refine hfL_nb (sh i bk) ⟨lk.1 - bk, by have := lk.2; omega⟩
          (bf ⟨t.1, by omega⟩ - bk)
          (by have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
              have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                Fin.ext (by dsimp [tk]; omega)
              have := congrArg af he; dsimp [lk]; omega) hd1 ?_
        let f0 := fL_it (sh i bk) ⟨lk.1 - bk, by have := lk.2; omega⟩
          (bf ⟨t.1, by omega⟩ - bk)
          (by have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
              have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                Fin.ext (by dsimp [tk]; omega)
              have := congrArg af he; dsimp [lk]; omega)
        have hsn_bij : Function.Bijective ((sgn nLast).comp f0) := by
          refine ⟨fun a b hab => hbij.1 ?_, fun w => ?_⟩
          · change liftL (fun _ => a) t = liftL (fun _ => b) t
            dsimp only [liftL, MeshTubeData.mkLiftL, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_pos hlast, dif_pos hlast]; exact congrArg _ hab
          · have hpt : (sh (sh i bk) (bf ⟨t.1, by omega⟩ - bk),
                (⟨lk.1 - bk - (bf ⟨t.1, by omega⟩ - bk), by have := lk.2; omega⟩ : Fin h)) =
                ck t :=
              Prod.ext ((hsh_add i bk _).trans
                  (congrArg (sh i) (Nat.add_sub_of_le (le_of_lt hbt_gt))))
                (Fin.ext (by
                  have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                    Fin.ext (by dsimp [tk]; omega)
                  have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af he
                  have h2' : bf ⟨t.1, by omega⟩ ≤ l.1 + 1 := hbf_le ⟨t.1, by omega⟩
                  have h3' : 1 ≤ ak := by rw [← hafe]; exact hap_pos ⟨t.1, by omega⟩
                  change l.1 + ak - bk - (bf ⟨t.1, by omega⟩ - bk) =
                    l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                  rw [hafe]; omega))
            let eqT := castInr hpt
            rcases hbij.2 (eqT w) with ⟨a, ha⟩
            refine ⟨a, eqT.injective ?_⟩
            change liftL (fun _ => a) t = eqT w at ha
            dsimp only [liftL, MeshTubeData.mkLiftL, LinearMap.coe_mk, AddHom.coe_mk] at ha
            rwa [dif_pos hlast] at ha
        cases nLast
        · exact hsn_bij
        · exact ⟨fun a b hab => hsn_bij.1 (by dsimp [sgn]; rw [hab]),
            fun w => let ⟨a, ha⟩ := hsn_bij.2 (-w); ⟨a, neg_injective ha⟩⟩
      · have h0map : ((LinearMap.proj t).comp (liftL.comp
            ({ toFun := fun w _ => w, map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl } :
              D.obj (Sum.inr (sh i bk, ⟨lk.1 - bk, by have := lk.2; omega⟩)) →ₗ[A]
              LMod i lk bk))) = 0 := LinearMap.ext fun w => by
          change liftL (fun _ => w) t = 0
          dsimp only [liftL, LinearMap.coe_mk, AddHom.coe_mk]; exact dif_neg hlast
        rw [h0map] at hbij
        have hxy := D.noniso _ _ ⟨LinearEquiv.ofBijective 0 hbij⟩
        have hntE : Nontrivial (Module.End A (D.obj (Sum.inr (ck t)))) :=
          (D.splitLocal _).1
        have hne0 : ∃ z : D.obj (Sum.inr (ck t)), z ≠ 0 := by
          by_contra hall
          exact (one_ne_zero : (1 : Module.End A (D.obj (Sum.inr (ck t)))) ≠ 0)
            (LinearMap.ext fun z => by
              by_contra hz; exact hall ⟨z, hz⟩)
        rcases hne0 with ⟨z, hz⟩
        rcases hbij.2 z with ⟨_, ha⟩; exact hz ha.symm
    have hlift_eq : ∀ (w : D.obj (Sum.inr (i, lk))) (t : Fin k),
        liftL (fun hL => fL_it i lk bk hL.1 w) t =
          if hlast : t.1 + 1 = k then
            if hR : l.1 + ak < h then
              castInr (u := (sh i (bf ⟨t.1, by omega⟩),
                  ⟨l.1 + ak - bf ⟨t.1, by omega⟩, by
                    have := hbf_le ⟨t.1, by omega⟩; omega⟩)) (v := ck t)
                (Prod.ext rfl (Fin.ext (by
                  have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                    Fin.ext (by dsimp [tk]; omega)
                  have hafe : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af he
                  change l.1 + ak - bf ⟨t.1, by omega⟩ =
                    l.1 + af (⟨t.1, by omega⟩ : Fin p).succ - bf ⟨t.1, by omega⟩
                  rw [hafe])))
                (sgn nLast (fL_it i ⟨l.1 + ak, hR⟩ (bf ⟨t.1, by omega⟩) (by
                  have h1 := hbf_le ⟨t.1, by omega⟩; have h2 := hap_pos ⟨t.1, by omega⟩
                  have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
                    Fin.ext (by dsimp [tk]; omega)
                  have h3 : af (⟨t.1, by omega⟩ : Fin p).succ = ak := congrArg af he
                  rw [h3] at h2; exact le_trans h1 (Nat.add_le_add_left h2 l.1)) w))
            else 0
          else 0 := fun w t => by
      dsimp only [liftL, MeshTubeData.mkLiftL, mkPiR, MeshTubeData.mkPiR,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hlast : t.1 + 1 = k
      · rw [dif_pos hlast, dif_pos hlast, dif_pos hak_lt]
        have hbt_gt : bk < bf ⟨t.1, by omega⟩ := by
          have h1 := (hmono ⟨t.1, by omega⟩).2
          have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
            Fin.ext (by dsimp [tk]; omega)
          rwa [he] at h1
        have hsum : bk + (bf ⟨t.1, by omega⟩ - bk) = bf ⟨t.1, by omega⟩ := by omega
        have hadd := LinearMap.congr_fun (hfL_add i lk bk (bf ⟨t.1, by omega⟩ - bk) (by
          have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
          have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
            Fin.ext (by dsimp [tk]; omega)
          have := congrArg af he; dsimp [lk]; omega)) w
        have hsn : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
            (eq : X ≃ₗ[A] Y) (nb : Bool) (x : X), eq (sgn nb x) = sgn nb (eq x) :=
          fun eq nb x => by cases nb <;> simp [sgn]
        rw [hsn, hsn]; congr 1
        have hadd2 : ∀ (b1 d1 b2 : ℕ) (hb : b1 + d1 = b2) (h1 : b1 + d1 ≤ lk.1)
            (h2 : b2 ≤ lk.1) (q1 : (sh (sh i b1) d1, (⟨lk.1 - b1 - d1, by omega⟩ : Fin h)) =
              ck t)
            (q2 : (sh i b2, (⟨lk.1 - b2, by omega⟩ : Fin h)) = ck t),
            castInr q1 (fL_it (sh i b1) ⟨lk.1 - b1, by omega⟩ d1 (by dsimp only; omega)
              (fL_it i lk b1 (by omega) w)) =
            castInr q2 (fL_it i lk b2 h2 w) := by
          rintro b1 d1 _ rfl h1 h2 q1 q2
          rw [LinearMap.congr_fun (hfL_add i lk b1 d1 h1) w]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          exact (show ∀ (i1 i2 : Fin e) (_ : i1 = i2) (u1 u2 : Fin h) (_ : u1 = u2)
              (wt : Fin e × Fin h) (_ : (i2, u2) = wt)
              (p1 : (i1, u1) = wt) (p2 : (i2, u2) = wt) (p0 : (i1, u1) = (i2, u2))
              (z0 : D.obj (Sum.inr (i1, u1))),
              castInr p1 z0 = castInr p2 (castInr p0 z0) from by
            rintro _ _ rfl _ _ rfl _ rfl p1 p2 p0 _
            cases p1; cases p2; cases p0; rfl)
            (sh (sh i b1) d1) (sh i (b1 + d1)) (hsh_add i b1 d1)
            ⟨lk.1 - b1 - d1, _⟩ ⟨lk.1 - (b1 + d1), _⟩ (Fin.ext (by dsimp; omega))
            (ck t) q2 q1 q2 _ _
        have hb2_le : bf ⟨t.1, by omega⟩ ≤ lk.1 := by
          have := hbf_le ⟨t.1, by omega⟩; have := hap_pos ⟨t.1, by omega⟩
          have he : (⟨t.1, by omega⟩ : Fin p).succ = tk.castSucc :=
            Fin.ext (by dsimp [tk]; omega)
          rw [he] at this; dsimp [lk, ak]; omega
        exact hadd2 bk (bf ⟨t.1, by omega⟩ - bk) (bf ⟨t.1, by omega⟩) hsum
          (hsum.symm ▸ hb2_le) hb2_le _ _
      · rw [dif_neg hlast, dif_neg hlast]
    -- Assemble new middle `mid₁ := addCases mid₀ (addCases ixL (Sum.inl ∘ pmp))`.
    let ixP : Fin kp → Fin e ⊕ (Fin e × Fin h) := fun a => Sum.inl (pmp a)
    let ixLP : Fin (kL + kp) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases ixL ixP
    let mid₁ : Fin (m₀ + (kL + kp)) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixLP
    let eM₁ : ((∀ a, D.obj (mid₀ a)) × LMod i lk bk × (∀ a, D.obj (ixP a))) ≃ₗ[A]
        ∀ a, D.obj (mid₁ a) :=
      (LinearEquiv.prodCongr (LinearEquiv.refl A _)
        ((LinearEquiv.prodCongr eL (LinearEquiv.refl A _)).trans (joinPi ixL ixP))).trans
        (joinPi mid₀ ixLP)
    have heCok : (sh i bk, (⟨lk.1 + (ak1 - ak) - bk, by
        have := haf_le tk.succ; dsimp [lk]; omega⟩ : Fin h)) = cokFn tk :=
      Prod.ext rfl (Fin.ext (by have := (hmono tk).1; dsimp [cokFn, lk, ak, ak1, bk]; omega))
    let eCk : D.obj (Sum.inr (sh i bk, ⟨lk.1 + (ak1 - ak) - bk, by
        have := haf_le tk.succ; dsimp [lk]; omega⟩)) ≃ₗ[A] D.obj (Sum.inr (cokFn tk)) :=
      castInr heCok
    have hcastInr_inv : ∀ {u v : Fin e × Fin h} (q1 : u = v) (q2 : v = u)
        (z : D.obj (Sum.inr u)), castInr q2 (castInr q1 z) = z := by
      intro _ _ p _ _; cases p; rfl
    let eR₁ : RMod i lk (ak1 - ak) ≃ₗ[A] RMod i l ak1 :=
      { toFun := fun f hR =>
          have h1 : lk.1 + (ak1 - ak) < h := by
            have := hR.1; have := (hmono tk).1; dsimp [lk, ak, ak1]; omega
          castInr (u := (i, ⟨lk.1 + (ak1 - ak), h1⟩)) (v := (i, ⟨l.1 + ak1, hR.1⟩))
            (Prod.ext rfl (Fin.ext (by have := (hmono tk).1; dsimp [lk, ak, ak1]; omega)))
            (f ⟨h1⟩)
        invFun := fun g hR =>
          have h1 : l.1 + ak1 < h := by
            have h2 := hR.1; have h3 := (hmono tk).1; dsimp [lk, ak, ak1] at h2 h3; omega
          castInr (u := (i, ⟨l.1 + ak1, h1⟩)) (v := (i, ⟨lk.1 + (ak1 - ak), hR.1⟩))
            (Prod.ext rfl (Fin.ext (by have := (hmono tk).1; dsimp [lk, ak, ak1]; omega)))
            (g ⟨h1⟩)
        left_inv := fun _ => funext fun ⟨_⟩ => hcastInr_inv _ _ _
        right_inv := fun _ => funext fun ⟨_⟩ => hcastInr_inv _ _ _
        map_add' := fun a₁ a₂ => funext fun _ => (castInr _).map_add (a₁ _) (a₂ _)
        map_smul' := fun c₁ a₁ => funext fun _ => (castInr _).map_smul c₁ (a₁ _) }
    have hfR_add : ∀ (x : D.obj (Sum.inr (i, l))) (d : ℕ) (hd : lk.1 + d < h),
        fR_it i lk d hd (fR_it i l ak hak_lt x) =
          castInr (u := (i, ⟨l.1 + (ak + d), by dsimp [lk] at hd; omega⟩))
            (v := (i, ⟨lk.1 + d, hd⟩))
            (Prod.ext rfl (Fin.ext (by dsimp [lk]; omega)))
            (fR_it i l (ak + d) (by dsimp [lk] at hd; omega) x) := by
      intro x d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        change D.fR i ⟨lk.1 + d, by omega⟩ ⟨lk.1 + (d + 1), hd⟩ (by dsimp; omega)
            (fR_it i lk d (by omega) (fR_it i l ak hak_lt x)) =
          castInr _ (D.fR i ⟨l.1 + (ak + d), by dsimp [lk] at hd; omega⟩
            ⟨l.1 + (ak + (d + 1)), by dsimp [lk] at hd; omega⟩ (by dsimp; omega)
            (fR_it i l (ak + d) (by dsimp [lk] at hd; omega) x))
        rw [ih (by omega)]
        exact (show ∀ (r₁ r₂ s₁ s₂ : Fin h) (_ : r₁ = r₂) (_ : s₁ = s₂)
            (p1 : s₁.1 = r₁.1 + 1) (p2 : s₂.1 = r₂.1 + 1)
            (q1 : (i, r₁) = (i, r₂)) (q2 : (i, s₁) = (i, s₂)) (w : D.obj (Sum.inr (i, r₁))),
            D.fR i r₂ s₂ p2 (castInr q1 w) = castInr q2 (D.fR i r₁ s₁ p1 w) from by
          rintro _ _ _ _ rfl rfl _ _ q1 q2 _; cases q1; cases q2; rfl)
          _ _ _ _ (Fin.ext (by dsimp [lk]; omega)) (Fin.ext (by dsimp [lk]; omega))
          _ _ _ _ _
    have hjR₁ : ∀ x : D.obj (Sum.inr (i, l)),
        eR₁ (fun hR => fR_it i lk (ak1 - ak) hR.1 (fR_it i l ak hak_lt x)) =
          fun hR => fR_it i l ak1 hR.1 x := fun x => by
      ext hR; dsimp only [eR₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hfR_add]
      have e1 : ak + (ak1 - ak) = ak1 := by have := (hmono tk).1; omega
      have hcc : ∀ {u v : Fin e × Fin h} (q1 : u = v) (q2 : v = u)
          (z : D.obj (Sum.inr u)),
          castInr q2 (castInr q1 z) = z := by intro _ _ q1 _ _; cases q1; rfl
      exact (show ∀ (m₁ m₂ : ℕ) (_ : m₁ = m₂) (r₁ : l.1 + m₁ < h) (r₂ : lk.1 + (ak1 - ak) < h)
          (r₃ : l.1 + m₂ < h) (q1 : (i, ⟨l.1 + m₁, r₁⟩) = (i, ⟨lk.1 + (ak1 - ak), r₂⟩))
          (q2 : (i, ⟨lk.1 + (ak1 - ak), r₂⟩) = (i, ⟨l.1 + m₂, r₃⟩)),
          castInr q2 (castInr q1 (fR_it i l m₁ r₁ x)) = fR_it i l m₂ r₃ x from by
        intro m₁ m₂ hm; subst hm; intro r₁ r₂ r₃ q1 q2
        exact hcc q1 q2 _) _ _ e1 _ _ _ _ _
    let qL' : LMod i lk bk →ₗ[A] D.obj (Sum.inr (cokFn tk)) :=
      eCk.toLinearMap.comp (if hL : bk ≤ lk.1 then
        have ha1_le : l.1 + ak1 ≤ h := by
          have := haf_le tk.succ; change af tk.succ ≤ _ at this; omega
        have hda_ok : lk.1 - bk + (ak1 - ak) < h := by
          have hm1 : ak < ak1 := (hmono tk).1
          have hb1 : 1 ≤ bk := hbp_pos tk
          have ha1 : ak1 ≤ h - l.1 := haf_le tk.succ
          have hlk : lk.1 = l.1 + ak := rfl; omega
        have hda_ok2 : lk.1 + (ak1 - ak) - bk < h := by
          have hm1 : ak < ak1 := (hmono tk).1
          have hb1 : 1 ≤ bk := hbp_pos tk
          have ha1 : ak1 ≤ h - l.1 := haf_le tk.succ
          have hlk : lk.1 = l.1 + ak := rfl; omega
        (sgn nL').comp ((castInr (u := (sh i bk, ⟨lk.1 - bk + (ak1 - ak), hda_ok⟩))
          (v := (sh i bk, ⟨lk.1 + (ak1 - ak) - bk, hda_ok2⟩))
          (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).toLinearMap.comp
          ((fR_it (sh i bk) ⟨lk.1 - bk, by have := lk.2; omega⟩ (ak1 - ak) hda_ok).comp
            (LinearMap.proj ⟨hL⟩)))
        else 0)
    let qP' : (∀ a, D.obj (ixP a)) →ₗ[A] D.obj (Sum.inr (cokFn tk)) :=
      eCk.toLinearMap.comp πP'
    let ιM₁ : D.obj (Sum.inr (i, l)) →ₗ[A] ∀ a, D.obj (mid₁ a) :=
      eM₁.toLinearMap.comp (LinearMap.prod ιM₀
        (LinearMap.prod
          ({ toFun := fun x hL => fL_it i lk bk hL.1 (fR_it i l ak hak_lt x)
             map_add' := fun x₁ x₂ => funext fun hL =>
               ((fL_it i lk bk hL.1).comp (fR_it i l ak hak_lt)).map_add x₁ x₂
             map_smul' := fun r x => funext fun hL =>
               ((fL_it i lk bk hL.1).comp (fR_it i l ak hak_lt)).map_smul r x } :
            D.obj (Sum.inr (i, l)) →ₗ[A] LMod i lk bk)
          (ιP'.comp (fR_it i l ak hak_lt))))
    let pSnd := LinearMap.snd A (∀ a, D.obj (mid₀ a)) (LMod i lk bk × ∀ a, D.obj (ixP a))
    let πM₁_raw :
        ((∀ a, D.obj (mid₀ a)) × LMod i lk bk × (∀ a, D.obj (ixP a))) →ₗ[A]
        ∀ t : Fin (k + 1), D.obj (Sum.inr (ck1 t)) :=
      finLastCasesLM (N := fun t => D.obj (Sum.inr (ck1 t)))
        (qL'.comp ((LinearMap.fst A _ _).comp pSnd) +
          qP'.comp ((LinearMap.snd A _ _).comp pSnd))
        (πM₀.comp (LinearMap.fst A _ _) + liftL.comp ((LinearMap.fst A _ _).comp pSnd))
    let πM₁ : (∀ a, D.obj (mid₁ a)) →ₗ[A] ∀ t : Fin (k + 1), D.obj (Sum.inr (ck1 t)) :=
      πM₁_raw.comp eM₁.symm.toLinearMap
    have hqR_last : ∀ vr : RMod i l ak1,
        eCk ((if hR : lk.1 + (ak1 - ak) < h then
          (sgn nR').comp ((fL_it i ⟨lk.1 + (ak1 - ak), hR⟩ bk
            (by have := hbf_le tk.castSucc; have := (hmono tk).1
                dsimp only [lk, ak, ak1]; omega)).comp
            (LinearMap.proj (PLift.up hR))) else 0) (eR₁.symm vr)) =
        (if hR : l.1 + ak1 < h then
          castInr (u := (sh i bk, ⟨l.1 + ak1 - bk, by
              have h1 : bf tk.castSucc ≤ l.1 + 1 := hbf_le tk.castSucc
              have h2 : 1 ≤ ak1 := hap_pos tk; change l.1 + ak1 - bf tk.castSucc < h; omega⟩))
            (v := cokFn tk) rfl
            (sgn nR' (fL_it i ⟨l.1 + ak1, hR⟩ bk
              (le_trans (hbf_le tk.castSucc) (Nat.add_le_add_left (hap_pos tk) l.1))
              (vr ⟨hR⟩)))
          else 0) := fun vr => by
      by_cases hR : l.1 + ak1 < h
      · have hR' : lk.1 + (ak1 - ak) < h := by
          have := (hmono tk).1; dsimp [lk, ak, ak1]; omega
        rw [dif_pos hR', dif_pos hR]
        dsimp only [eCk, eR₁, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.coe_symm_mk]
        have hsn : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
            (eq : X ≃ₗ[A] Y) (nb : Bool) (x : X), eq (sgn nb x) = sgn nb (eq x) :=
          fun eq nb x => by cases nb <;> simp [sgn]
        rw [hsn]; refine congrArg (sgn nR') ?_
        dsimp only [castInr, fL_it, sh]
        have e1 : lk.1 + (ak1 - ak) = l.1 + ak1 := by
          have := (hmono tk).1; dsimp [lk, ak, ak1]; omega
        exact (show ∀ (s1 s2 : Fin h) (_ : s1 = s2)
            (hs1 : s1.1 - bk < h) (hs2 : s2.1 - bk < h)
            (hb_1 : bk ≤ s1.1) (hb_2 : bk ≤ s2.1)
            (q1 : (i, s2) = (i, s1))
            (q2 : (sh i bk, (⟨s1.1 - bk, hs1⟩ : Fin h)) = (sh i bk, ⟨s2.1 - bk, hs2⟩))
            (w : D.obj (Sum.inr (i, s2))),
            D.castInr q2 (D.fL_it i s1 bk hb_1 (D.castInr q1 w)) =
              D.fL_it i s2 bk hb_2 w from by
          rintro _ _ rfl _ _ _ _ q1 q2 _; cases q1; cases q2; rfl)
          ⟨lk.1 + (ak1 - ak), hR'⟩ ⟨l.1 + ak1, hR⟩ (Fin.ext e1) _ _ _ _ _ _ (vr ⟨hR⟩)
      · have hR' : ¬ lk.1 + (ak1 - ak) < h := by
          have := (hmono tk).1; dsimp [lk, ak, ak1]; omega
        simp only [hR', hR, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    have hpm_last : ∀ q, πM₁ (eM₁ q) (Fin.last k) = qL' q.2.1 + qP' q.2.2 := fun q => by
      change πM₁_raw (eM₁.symm (eM₁ q)) (Fin.last k) = _
      rw [eM₁.symm_apply_apply]; exact finLastCasesLM_last _ _ q
    have hpm_cs : ∀ q (s : Fin k), πM₁ (eM₁ q) s.castSucc = πM₀ q.1 s + liftL q.2.1 s :=
      fun q s => by
        change πM₁_raw (eM₁.symm (eM₁ q)) s.castSucc = _
        rw [eM₁.symm_apply_apply]; exact finLastCasesLM_castSucc _ _ q s
    have hpm_symm_last : ∀ vm, πM₁ vm (Fin.last k) =
        qL' (eM₁.symm vm).2.1 + qP' (eM₁.symm vm).2.2 := fun vm => by
      simpa only [eM₁.apply_symm_apply] using hpm_last (eM₁.symm vm)
    have hpm_symm_cs : ∀ vm (s : Fin k), πM₁ vm s.castSucc =
        πM₀ (eM₁.symm vm).1 s + liftL (eM₁.symm vm).2.1 s := fun vm s => by
      simpa only [eM₁.apply_symm_apply] using hpm_cs (eM₁.symm vm) s
    have hιM₁_def : ∀ x, ιM₁ x = eM₁ (ιM₀ x,
        (fun hL => fL_it i lk bk hL.1 (fR_it i l ak hak_lt x)),
        ιP' (fR_it i l ak hak_lt x)) := fun _ => rfl
    have hcl₁ : ∀ c, inTubeCluster S (mid₁ c) := fun c =>
      Fin.addCases (motive := fun c => inTubeCluster S (mid₁ c))
        (fun a => by simpa only [mid₁, Fin.addCases_left] using hcl₀ a)
        (fun d => by
          change inTubeCluster S (Fin.addCases mid₀ ixLP (Fin.natAdd m₀ d))
          rw [Fin.addCases_right]
          exact Fin.addCases (motive := fun d => inTubeCluster S (ixLP d))
            (fun a => by simpa only [ixLP, Fin.addCases_left] using hclL a)
            (fun a => by simp only [ixLP, Fin.addCases_right, ixP, inTubeCluster]) d) c
    have heM_1 : ∀ (a₀ : Fin m₀) (u : D.obj (mid₀ a₀)),
        eM₁.symm (Pi.single (Fin.castAdd (kL + kp) a₀)
          (D.castD (Fin.addCases_left
            (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) a₀).symm u)) =
        (Pi.single a₀ u, 0, 0) := (D.joinPi3_symm mid₀ ixL pmp eL).1
    have heM_2 : ∀ (aL : Fin kL) (u : D.obj (ixL aL)),
        eM₁.symm (Pi.single (Fin.natAdd m₀ (Fin.castAdd kp aL))
          (D.castD ((Fin.addCases_right (motive := fun _ => Fin e ⊕ (Fin e × Fin h))
            (Fin.castAdd kp aL)).trans
            (Fin.addCases_left (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) aL)).symm u)) =
        (0, eL.symm (Pi.single aL u), 0) := (D.joinPi3_symm mid₀ ixL pmp eL).2
    clear_value eM₁ πM₁ ιM₁ eR₁ eCk
    clear πM₁_raw
    refine ⟨m₀ + (kL + kp), mid₁, nR', ιM₁, πM₁, hcl₁,
      fun c => ?_, fun x => ?_, fun vm vr h0 => ?_, fun y hy g => ?_, fun a t => ?_⟩
    · rcases hs' (eCk.symm (c (Fin.last k))) with ⟨r', l', p', h1⟩
      let cSub : ∀ s : Fin k, D.obj (Sum.inr (ck s)) := fun s =>
        @HSub.hSub _ _ _ (@instHSub _ (D.instAG (Sum.inr (ck s))).toSub)
          (c s.castSucc) (liftL l' s)
      rcases hs₀ cSub with ⟨vm₀, vr₀, h2⟩
      let w := vr₀ ⟨hak_lt⟩
      let rAdd : RMod i lk (ak1 - ak) := fun hR => fR_it i lk (ak1 - ak) hR.1 w
      let lAdd : LMod i lk bk := fun hL => fL_it i lk bk hL.1 w
      refine ⟨eM₁ (vm₀, l' + lAdd, p' + ιP' w), eR₁ (r' + rAdd), funext fun t => ?_⟩
      refine Fin.lastCases ?_ (fun s => ?_) t
      · have hM := hpm_last (vm₀, l' + lAdd, p' + ιP' w)
        have hR0 : mkPiR (k + 1) hk nR' (eR₁ (r' + rAdd)) (Fin.last k) =
            eCk ((if hR : lk.1 + (ak1 - ak) < h then
              (sgn nR').comp ((fL_it i ⟨lk.1 + (ak1 - ak), hR⟩ bk
                (by have := hbf_le tk.castSucc; have := (hmono tk).1
                    dsimp only [lk, ak, ak1]; omega)).comp
                (LinearMap.proj (PLift.up hR))) else 0) (r' + rAdd)) := by
          have hq := (hqR_last (eR₁ (r' + rAdd))).symm
          rw [eR₁.symm_apply_apply] at hq
          refine (show mkPiR (k + 1) hk nR' (eR₁ (r' + rAdd)) (Fin.last k) = _ from ?_).trans hq
          dsimp only [mkPiR, MeshTubeData.mkPiR, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last,
            castInr, fL_it, sgn]
          rw [dif_pos rfl]
          by_cases hR : l.1 + ak1 < h
          · have hR' : l.1 + af ⟨k + 1, Nat.lt_succ_of_le hk⟩ < h := hR
            rw [dif_pos hR', dif_pos hR]; cases nR' <;> rfl
          · have hR' : ¬ l.1 + af ⟨k + 1, Nat.lt_succ_of_le hk⟩ < h := hR
            rw [dif_neg hR', dif_neg hR]
        change πM₁ _ (Fin.last k) + mkPiR (k + 1) hk nR' _ (Fin.last k) = c (Fin.last k)
        rw [hM, hR0, qL'.map_add, qP'.map_add, map_add, eCk.map_add]
        have h1' := congrArg eCk h1; have hc1' := congrArg eCk (hc' w)
        simp only [map_add, map_zero, eCk.apply_symm_apply] at h1' hc1'
        have hrw : ∀ a b u v x y : D.obj (Sum.inr (cokFn tk)),
            ((a + b) + (u + v)) + (x + y) = (x + a + u) + (y + b + v) := by intros; abel
        rw [hrw]; exact (congrArg₂ (· + ·) h1' hc1').trans (add_zero _)
      · have hM : πM₁ (eM₁ (vm₀, l' + lAdd, p' + ιP' w)) s.castSucc =
            πM₀ vm₀ s + (liftL l' s + liftL lAdd s) := by
          rw [hpm_cs]
          rw [liftL.map_add, Pi.add_apply]
        have hR0 : mkPiR (k + 1) hk nR' (eR₁ (r' + rAdd)) s.castSucc = 0 :=
          dif_neg (by dsimp only [Fin.val_castSucc]; have := s.2; omega)
        change πM₁ _ s.castSucc + mkPiR (k + 1) hk nR' _ s.castSucc = c s.castSucc
        rw [hM, hR0, add_zero, hlift_eq w s]
        let _ : AddCommGroup (D.obj (Sum.inr (ck s))) := D.instAG (Sum.inr (ck s))
        let cs : D.obj (Sum.inr (ck s)) := c s.castSucc
        have h2s : πM₀ vm₀ s + mkPiR k (Nat.le_of_succ_le hk) nLast vr₀ s =
            cs - liftL l' s := congrFun h2 s
        change πM₀ vm₀ s + (liftL l' s + mkPiR k (Nat.le_of_succ_le hk) nLast vr₀ s) = cs
        rw [show πM₀ vm₀ s + (liftL l' s + mkPiR k (Nat.le_of_succ_le hk) nLast vr₀ s) =
          (πM₀ vm₀ s + mkPiR k (Nat.le_of_succ_le hk) nLast vr₀ s) + liftL l' s by abel,
          h2s, sub_add_cancel]
    · ext t; refine Fin.lastCases ?_ (fun s => ?_) t
      · have hM : πM₁ (ιM₁ x) (Fin.last k) =
            qL' (fun hL => fL_it i lk bk hL.1 (fR_it i l ak hak_lt x)) +
              qP' (ιP' (fR_it i l ak hak_lt x)) := by
          rw [hιM₁_def]; exact hpm_last _
        have hq := hqR_last (fun hR => fR_it i l ak1 hR.1 x)
        rw [← hjR₁ x, eR₁.symm_apply_apply] at hq
        have hR0 : mkPiR (k + 1) hk nR' (fun hR => fR_it i l ak1 hR.1 x) (Fin.last k) =
            eCk ((if hR : lk.1 + (ak1 - ak) < h then
              (sgn nR').comp ((fL_it i ⟨lk.1 + (ak1 - ak), hR⟩ bk
                (by have := hbf_le tk.castSucc; have := (hmono tk).1
                    dsimp only [lk, ak, ak1]; omega)).comp
                (LinearMap.proj (PLift.up hR))) else 0)
              (fun hR => fR_it i lk (ak1 - ak) hR.1 (fR_it i l ak hak_lt x))) := by
          refine (show mkPiR (k + 1) hk nR' (fun hR => fR_it i l ak1 hR.1 x) (Fin.last k) =
            _ from ?_).trans hq.symm
          dsimp only [mkPiR, MeshTubeData.mkPiR, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last,
            castInr, fL_it, sgn]
          rw [dif_pos rfl]
          by_cases hR : l.1 + ak1 < h
          · have hR' : l.1 + af ⟨k + 1, Nat.lt_succ_of_le hk⟩ < h := hR
            rw [dif_pos hR', dif_pos hR]; cases nR' <;> rfl
          · have hR' : ¬ l.1 + af ⟨k + 1, Nat.lt_succ_of_le hk⟩ < h := hR
            rw [dif_neg hR', dif_neg hR]
        change πM₁ (ιM₁ x) (Fin.last k) +
          mkPiR (k + 1) hk nR' (fun hR => fR_it i l ak1 hR.1 x) (Fin.last k) = 0
        rw [hM, hR0]
        have hc1' := congrArg eCk (hc' (fR_it i l ak hak_lt x))
        simp only [map_add, map_zero] at hc1'
        rw [← hc1']
        dsimp only [qL', qP', fL_it, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.coe_mk, AddHom.coe_mk]
        abel
      · have hπR_s : mkPiR (k + 1) hk nR'
            (fun hR => fR_it i l ak1 hR.1 x) s.castSucc = 0 :=
          dif_neg (by dsimp only [Fin.val_castSucc]; have := s.2; omega)
        have hπM_s : πM₁ (ιM₁ x) s.castSucc =
            πM₀ (ιM₀ x) s +
              liftL (fun hL => fL_it i lk bk hL.1 (fR_it i l ak hak_lt x)) s := by
          rw [hιM₁_def]; exact hpm_cs _ s
        change πM₁ (ιM₁ x) s.castSucc +
          mkPiR (k + 1) hk nR' (fun hR => fR_it i l ak1 hR.1 x) s.castSucc = 0
        rw [hπR_s, add_zero, hπM_s, hlift_eq (fR_it i l ak hak_lt x) s]
        exact congrFun (hc₀ x) s
    · set q := eM₁.symm vm
      let rLast : D.obj (Sum.inr (cokFn tk)) := mkPiR (k + 1) hk nR' vr (Fin.last k)
      have hlast : qL' q.2.1 + qP' q.2.2 + rLast = 0 := by
        have hl0 : πM₁ vm (Fin.last k) + mkPiR (k + 1) hk nR' vr (Fin.last k) = 0 :=
          congrFun h0 (Fin.last k)
        rw [hpm_symm_last] at hl0; exact hl0
      have hπR_l : mkPiR (k + 1) hk nR' vr (Fin.last k) =
          eCk ((if hR : lk.1 + (ak1 - ak) < h then
            (sgn nR').comp ((fL_it i ⟨lk.1 + (ak1 - ak), hR⟩ bk
              (by have := hbf_le tk.castSucc; have := (hmono tk).1
                  dsimp only [lk, ak, ak1]; omega)).comp
              (LinearMap.proj (PLift.up hR))) else 0) (eR₁.symm vr)) := by
        rw [hqR_last]; dsimp only [mkPiR, MeshTubeData.mkPiR, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_pos (by simp only [Fin.val_last])]; rfl
      dsimp only [rLast] at hlast; rw [hπR_l] at hlast
      rcases hx' (eR₁.symm vr) q.2.1 q.2.2 (eCk.injective (by
        rw [map_add, map_add, map_zero, ← hlast]
        dsimp only [qL', qP', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; abel))
        with ⟨w, hwR, hwL, hwP⟩
      rcases hx₀ q.1 (fun _ => w) (funext fun s => by
        let _ : AddCommGroup (D.obj (Sum.inr (ck s))) := D.instAG (Sum.inr (ck s))
        let rS : D.obj (Sum.inr (ck s)) := mkPiR (k + 1) hk nR' vr s.castSucc
        have hs : πM₀ q.1 s + liftL q.2.1 s + rS = 0 := by
          have hs0 : πM₁ vm s.castSucc + mkPiR (k + 1) hk nR' vr s.castSucc = 0 :=
            congrFun h0 s.castSucc
          rw [hpm_symm_cs] at hs0; exact hs0
        have hπR_s : rS = 0 :=
          dif_neg (by dsimp only [Fin.val_castSucc]; have := s.2; omega)
        rw [hπR_s, add_zero, ← hwL] at hs
        have hle_s := hlift_eq w s
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hs
        rwa [hle_s] at hs) with ⟨x, hxM, hxR⟩
      have hxw : fR_it i l ak hak_lt x = w := congrFun hxR ⟨hak_lt⟩
      refine ⟨x, eM₁.symm.injective ?_, ?_⟩
      · rw [hιM₁_def, eM₁.symm_apply_apply]
        refine Prod.ext hxM (Prod.ext ?_ ?_)
        · rw [← hwL]; ext hL; exact congrArg (fL_it i lk bk hL.1) hxw
        · rw [← hwP]; exact congrArg ιP' hxw
      · have hj := hjR₁ x
        have hfun : (fun hR : PLift (lk.1 + (ak1 - ak) < h) =>
            fR_it i lk (ak1 - ak) hR.1 (fR_it i l ak hak_lt x)) = eR₁.symm vr := by
          rw [← hwR]; ext hR; exact congrArg (fR_it i lk (ak1 - ak) hR.1) hxw
        rw [hfun, eR₁.apply_symm_apply] at hj; exact hj.symm
    · rcases hl₀ y hy g with ⟨αM₀, αR₀, hα₀⟩
      let αZ : D.obj (Sum.inr (i, lk)) →ₗ[A] D.obj y :=
        αR₀.comp (LinearMap.pi fun _ => LinearMap.id)
      have hnot_strip : rInt i lk (ak1 - ak) bk y ∧ y ≠ Sum.inr (i, lk) := by
        have hcell : ∀ a' < ak1 - ak, ∀ b' < bk, b' ≤ lk.1 + a' →
            ∀ hlt : lk.1 + a' - b' < h, y ≠ Sum.inr (sh i b', ⟨lk.1 + a' - b', hlt⟩) := by
          intro a' ha' b' hb' hle hlt heq; subst heq
          exact huncov tk (ak + a') (by omega) (by have := (hmono tk).1; omega) b' hb'
            (have hha : l.1 + (ak + a') < h := by
               have := (hmono tk).1; have := haf_le tk.succ
               dsimp only [ak, ak1] at *; omega
             have hhb : b' ≤ l.1 := by
               have := hbf_le tk.castSucc; dsimp only [bk] at hb'; omega
             Or.inr (Or.inr ⟨hha, hhb,
              by have hpt : (⟨(i.1 + b') % e, Nat.mod_lt _ D.he⟩,
                     (⟨l.1 + (ak + a') - b', by omega⟩ : Fin h)) =
                     (sh i b', ⟨lk.1 + a' - b', hlt⟩) :=
                   Prod.ext rfl (Fin.ext (by dsimp only [lk]; omega))
                 exact hpt.symm ▸ (hy : _ ∈ S)⟩))
        exact ⟨fun a' ha' b' hb' _ => hcell a' ha' b' hb',
          by simpa [hsh0] using hcell 0 hda 0 hbk1 (Nat.zero_le _) hak_lt⟩
      rcases hl' y hnot_strip.1 αZ (hnot_bij_ne hnot_strip.2.symm αZ)
        with ⟨βR, βL, βP, hβ⟩
      let αM₁ : (∀ a, D.obj (mid₁ a)) →ₗ[A] D.obj y :=
        (αM₀.comp (LinearMap.fst A _ _) +
          βL.comp ((LinearMap.fst A _ _).comp pSnd) +
          βP.comp ((LinearMap.snd A _ _).comp pSnd)).comp eM₁.symm.toLinearMap
      refine ⟨αM₁, βR.comp eR₁.symm.toLinearMap, fun x => ?_⟩
      have hL1 : αM₁ (ιM₁ x) = αM₀ (ιM₀ x) +
          βL (fun hL => fL_it i lk bk hL.1 (fR_it i l ak hak_lt x)) +
          βP (ιP' (fR_it i l ak hak_lt x)) := by
        rw [hιM₁_def]; dsimp only [αM₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [eM₁.symm_apply_apply]; rfl
      have hR1 : (βR.comp eR₁.symm.toLinearMap) (fun hR => fR_it i l ak1 hR.1 x) =
          βR (fun hR => fR_it i lk (ak1 - ak) hR.1 (fR_it i l ak hak_lt x)) := by
        change βR (eR₁.symm _) = _; rw [← hjR₁ x, eR₁.symm_apply_apply]
      change αM₁ (ιM₁ x) +
        (βR.comp eR₁.symm.toLinearMap) (fun hR => fR_it i l ak1 hR.1 x) = g x
      rw [hL1, hR1]
      have h1 := hα₀ x; have h2 := hβ (fR_it i l ak hak_lt x)
      change αM₀ (ιM₀ x) + αZ (fR_it i l ak hak_lt x) = g x at h1
      dsimp only [fL_it, LinearMap.coe_mk, AddHom.coe_mk] at h2 ⊢
      rw [← h1, ← h2]; abel
    · exact D.mkLeftApprox_nb_step hnot_bij_ne i lk bk hsubL
        (fun a => let ⟨hL, hx⟩ := hixL a; ⟨hL, hx⟩)
        (fun hL he => by
          have h0 := congrArg (fun q : Fin e × Fin h => q.2.1) (Sum.inr.inj he)
          have hlo : bk ≤ l.1 + ak := hL
          have h1 : ak < ak1 := (hmono tk).1
          have h4 : ak1 ≤ h - l.1 := haf_le tk.succ
          change l.1 + ak - bk = l.1 + ak1 - bk at h0; omega)
        eL qL' qP' πM₀ liftL eM₁ πM₁ heM_1 heM_2 hpm_last hpm_cs hnb₀ hlift_nb a t

lemma MeshTubeData.mkLeftApprox {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    let _ := D.instAG; let _ := D.instModA
    ∀ (S : Finset (Fin e × Fin h)) (u : Fin e × Fin h), u ∉ S →
      ∃ (m n : ℕ) (mid : Fin m → Fin e ⊕ (Fin e × Fin h)) (cok : Fin n → Fin e × Fin h),
        (∀ a, inTubeCluster S (mid a)) ∧
        (∀ w, (∃ b, cok b = w) ↔ coParetoStep e h D.he S u w) ∧
        ∃ (ι : D.obj (Sum.inr u) →ₗ[A] ∀ a : Fin m, D.obj (mid a))
          (π : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] ∀ b : Fin n, D.obj (Sum.inr (cok b))),
          Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι ∧
          (∀ y, inTubeCluster S y → ∀ g : D.obj (Sum.inr u) →ₗ[A] D.obj y,
            ∃ f : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] D.obj y, f.comp ι = g) ∧
          (∀ (a : Fin m) (b : Fin n),
            ¬ Function.Bijective ((LinearMap.proj b).comp
              (π.comp (LinearMap.single A (fun a' => D.obj (mid a')) a)))) := by
  classical
  let _ := D.instAG; let _ := D.instModK; let _ := D.instModA
  let _ := D.instTower; let _ := D.instFD
  let sh : Fin e → ℕ → Fin e := fun i k => ⟨(i.1 + k) % e, Nat.mod_lt _ D.he⟩
  have hsh0 : ∀ i : Fin e, sh i 0 = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsh_add : ∀ (i : Fin e) a b, sh (sh i a) b = sh i (a + b) := fun i a b =>
    Fin.ext (by dsimp only [sh]; rw [Nat.mod_add_mod, add_assoc])
  let sgn : ∀ {M : Type u} [AddCommGroup M] [Module A M], Bool → (M →ₗ[A] M) :=
    fun b => if b then -LinearMap.id else LinearMap.id
  rcases D.not_bij_helpers with
    ⟨hnot_bij_of_diff, hnot_bij_neg, hnot_bij_ne, hnot_bij_comp_mid, hmesh_not_split⟩
  let joinPi {k₁ k₂ : ℕ} := D.joinPi (k₁ := k₁) (k₂ := k₂)
  have packProp := D.packProp
  let fR_it := D.fR_it
  let castInr : ∀ {u v : Fin e × Fin h}, u = v →
      (D.obj (Sum.inr u) ≃ₗ[A] D.obj (Sum.inr v)) := D.castInr
  let fL_it := D.fL_it
  rcases D.fL_helpers with ⟨hfR_nb, hfL_nb, hfL_add⟩
  -- Two-step induction building `A × B` rectangular exact sequences (`1 ≤ a ≤ h - l`, `1 ≤ b ≤
  -- l+1`)
  -- via `exactSeq_splice`, carrying exact projective direct sums `∀ t : Fin k, D.obj (Sum.inl _)`.
  let RMod (i : Fin e) (l : Fin h) (a : ℕ) : Type u :=
    ∀ hR : PLift (l.1 + a < h), D.obj (Sum.inr (i, ⟨l.1 + a, hR.1⟩))
  let LMod (i : Fin e) (l : Fin h) (b : ℕ) : Type u :=
    ∀ _ : PLift (b ≤ l.1), D.obj (Sum.inr (sh i b, ⟨l.1 - b, by have := l.2; omega⟩))
  let rInt (i : Fin e) (l : Fin h) (a b : ℕ) (y : Fin e ⊕ (Fin e × Fin h)) : Prop :=
    ∀ a' < a, ∀ b' < b, (a' ≠ 0 ∨ b' ≠ 0) → b' ≤ l.1 + a' →
      ∀ hlt : l.1 + a' - b' < h, y ≠ Sum.inr (sh i b', ⟨l.1 + a' - b', hlt⟩)
  let RectOK := D.RectOK
  have hrect := D.mkRect hinj
  -- Step 3: Ferrers-staircase left approximation via `stairPts_spec`.
  have hleftApprox : ∀ (S : Finset (Fin e × Fin h)) (u : Fin e × Fin h), u ∉ S →
      ∃ (m n : ℕ) (mid : Fin m → Fin e ⊕ (Fin e × Fin h)) (cok : Fin n → Fin e × Fin h),
        (∀ a, inTubeCluster S (mid a)) ∧
        (∀ w, (∃ b, cok b = w) ↔ coParetoStep e h D.he S u w) ∧
        ∃ (ι : D.obj (Sum.inr u) →ₗ[A] ∀ a : Fin m, D.obj (mid a))
          (π : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] ∀ b : Fin n, D.obj (Sum.inr (cok b))),
          Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι ∧
          (∀ y, inTubeCluster S y → ∀ g : D.obj (Sum.inr u) →ₗ[A] D.obj y,
            ∃ f : (∀ a : Fin m, D.obj (mid a)) →ₗ[A] D.obj y, f.comp ι = g) ∧
          (∀ (a : Fin m) (b : Fin n),
            ¬ Function.Bijective ((LinearMap.proj b).comp
              (π.comp (LinearMap.single A (fun a' => D.obj (mid a')) a)))) := by
    intro S ⟨i, l⟩ hu
    rcases stairPts_spec D.he S (i, l) hu with
      ⟨p, af, bf, haf0, hbf0, hbfp, hafp, hmono, hcov, huncov, hstep⟩
    have hbp_pos : ∀ t : Fin p, 1 ≤ bf t.castSucc := fun t => by
      have := (hmono t).2; omega
    have hap_pos : ∀ t : Fin p, 1 ≤ af t.succ := fun t => by
      have := (hmono t).1; omega
    have haf_le : ∀ t : Fin (p + 1), af t ≤ h - l.1 := fun t => by
      have hmon : ∀ k (hk : k ≤ p), af ⟨k, by omega⟩ ≤ af (Fin.last p) := fun k => by
        have step : ∀ r j (hj : j ≤ p), p - j = r → af ⟨j, by omega⟩ ≤ af (Fin.last p) := by
          intro r; induction r with
          | zero =>
            intro j hj hr
            exact le_of_eq (congrArg af (Fin.ext (show j = p by omega)))
          | succ r ih =>
            intro j hj hr; have hlt : j < p := by omega
            exact (le_of_lt (hmono ⟨j, hlt⟩).1).trans (ih (j + 1) (by omega) (by omega))
        exact fun hk => step (p - k) k hk rfl
      exact (hmon t.1 (Nat.le_of_lt_succ t.2)).trans hafp
    have hbf_le : ∀ t : Fin (p + 1), bf t ≤ l.1 + 1 := fun t => by
      have hmon : ∀ k (hk : k ≤ p), bf ⟨k, by omega⟩ ≤ bf 0 := fun k => by
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk; exact (le_of_lt (hmono ⟨k, by omega⟩).2).trans (ih (by omega))
      exact (hmon t.1 (Nat.le_of_lt_succ t.2)).trans hbf0
    let cokFn : Fin p → Fin e × Fin h := fun t =>
      (sh i (bf t.castSucc), ⟨l.1 + af t.succ - bf t.castSucc, by
        have := hap_pos t; have := haf_le t.succ; have := hbp_pos t; have := hbf_le t.castSucc
        omega⟩)
    have hcok_eq : ∀ t : Fin p, cokFn t = tubeCorner e h D.he (i, l) (af t.succ) (bf t.castSucc)
        (hap_pos t) (haf_le t.succ) (hbp_pos t) := fun t => by
      have ha1 := hap_pos t; have ha2 := haf_le t.succ
      have hb1 := hbp_pos t; have hb2 := hbf_le t.castSucc
      dsimp only [cokFn, tubeCorner, sh]
      split_ifs with htop
      · exact Prod.ext (Fin.ext (by dsimp; rw [htop, add_assoc])) (Fin.ext (by dsimp; omega))
      · exact Prod.ext rfl rfl
    -- Prefix induction on `k ≤ p` building the exact staircase through step `k`.
    let mkPiR := D.mkPiR i l af bf hap_pos haf_le hbp_pos hbf_le
    have hpref := D.mkLeftApprox_pref hinj S i l af bf haf0 hmono hcov huncov
      hap_pos haf_le hbp_pos hbf_le
    -- Specialize `hpref p le_rfl` and fold the final `RMod i l (af (Fin.last p))` into `mid`.
    rcases hpref p le_rfl with ⟨m₀, mid₀, nLast, ιM₀, πM₀, hcl₀, hs₀, hc₀, hx₀, hl₀, hnb₀⟩
    let ap := af (Fin.last p)
    rcases packProp (l.1 + ap < h) (fun hR => Sum.inr (i, ⟨l.1 + ap, hR⟩))
      with ⟨kR, ixR, hsubR, hixR, ⟨eR⟩⟩
    have hclR : ∀ a : Fin kR, inTubeCluster S (ixR a) := fun a => by
      rcases hixR a with ⟨hR, hixa⟩; rw [hixa]
      rcases hcov (Fin.last p) with ⟨ha, _⟩ | hb | ⟨_, _, hm⟩
      · dsimp only at ha; omega
      · rw [hbfp] at hb; omega
      · have heq_pt : (⟨(i.1 + bf (Fin.last p)) % e, Nat.mod_lt _ D.he⟩,
            (⟨l.1 + af (Fin.last p) - bf (Fin.last p), by
              change af (Fin.last p) ≤ _ at hafp; rw [hbfp]; omega⟩ : Fin h)) =
            (i, ⟨l.1 + ap, hR⟩) :=
          Prod.ext (by simp only [hbfp, add_zero]; exact hsh0 i)
            (Fin.ext (by dsimp only [ap]; rw [hbfp, Nat.sub_zero]))
        exact heq_pt ▸ hm
    let mid : Fin (m₀ + kR) → Fin e ⊕ (Fin e × Fin h) := Fin.addCases mid₀ ixR
    let eM : ((∀ a, D.obj (mid₀ a)) × RMod i l ap) ≃ₗ[A] ∀ a, D.obj (mid a) :=
      (LinearEquiv.prodCongr (LinearEquiv.refl A _) eR).trans (joinPi mid₀ ixR)
    let ι : D.obj (Sum.inr (i, l)) →ₗ[A] ∀ a, D.obj (mid a) :=
      eM.toLinearMap.comp (LinearMap.prod ιM₀
        ({ toFun := fun x hR => fR_it i l ap hR.1 x
           map_add' := fun x₁ x₂ => funext fun hR => (fR_it i l ap hR.1).map_add x₁ x₂
           map_smul' := fun r x => funext fun hR => (fR_it i l ap hR.1).map_smul r x } :
          D.obj (Sum.inr (i, l)) →ₗ[A] RMod i l ap))
    let πR₀ : RMod i l ap →ₗ[A] ∀ t : Fin p, D.obj (Sum.inr (cokFn t)) :=
      mkPiR p le_rfl nLast
    let π : (∀ a, D.obj (mid a)) →ₗ[A] ∀ t : Fin p, D.obj (Sum.inr (cokFn t)) :=
      (πM₀.comp (LinearMap.fst A _ _) + πR₀.comp (LinearMap.snd A _ _)).comp eM.symm.toLinearMap
    refine ⟨_, p, mid, cokFn, fun a => Fin.addCases
        (fun a₀ => by dsimp only [mid]; rw [Fin.addCases_left]; exact hcl₀ a₀)
        (fun aR => by dsimp only [mid]; rw [Fin.addCases_right]; exact hclR aR) a,
      fun w => ⟨fun ⟨t, ht⟩ => (hstep w).mpr ⟨t, hap_pos t, haf_le t.succ, hbp_pos t,
          ht.symm.trans (hcok_eq t)⟩,
        fun hw => let ⟨t, _, _, _, hwt⟩ := (hstep w).mp hw; ⟨t, (hcok_eq t).trans hwt.symm⟩⟩,
      ι, π,
      fun c => let ⟨vm, vr, h⟩ := hs₀ c; ⟨eM (vm, vr), by
        dsimp only [π, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
        rw [eM.symm_apply_apply]; exact h⟩,
      ?_,
      fun y hy g => let ⟨αM, αR, hα⟩ := hl₀ y hy g
        ⟨(αM.comp (LinearMap.fst A _ _) + αR.comp (LinearMap.snd A _ _)).comp eM.symm.toLinearMap,
          LinearMap.ext fun x => by
            dsimp only [ι, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
              LinearMap.snd_apply, LinearMap.prod_apply, LinearEquiv.coe_toLinearMap]
            rw [eM.symm_apply_apply]; exact hα x⟩,
      fun a t => ?_⟩
    · ext v; simp only [LinearMap.mem_ker, LinearMap.mem_range]
      refine ⟨fun hv => ?_, fun ⟨x, hx⟩ => ?_⟩
      · rcases hx₀ (eM.symm v).1 (eM.symm v).2 hv with ⟨x, h1, h2⟩
        exact ⟨x, eM.symm.injective (by
          dsimp only [ι, LinearMap.comp_apply, LinearMap.prod_apply, LinearEquiv.coe_toLinearMap]
          rw [eM.symm_apply_apply]; exact Prod.ext h1 h2)⟩
      · rw [← hx]
        dsimp only [π, ι, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.prod_apply, LinearEquiv.coe_toLinearMap]
        rw [eM.symm_apply_apply]; exact hc₀ x
    · refine Fin.addCases (fun a₀ => ?_) (fun aR => ?_) a
      · intro hbij; apply hnb₀ a₀ t
        have hcd_inv : ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
            D.castD q2 (D.castD q1 u) = u := by rintro _ _ rfl q2 _; cases q2; rfl
        have hq0 : mid (Fin.castAdd kR a₀) = mid₀ a₀ := Fin.addCases_left a₀
        have hval : ∀ v, π (Pi.single (Fin.castAdd kR a₀) v) t =
            πM₀ (Pi.single a₀ (D.castD hq0 v)) t := fun v => by
          have hjl := (D.joinPi_symm_single mid₀ ixR).1 a₀ v
          change (πM₀ ((eM.symm (Pi.single _ v)).1) + πR₀ ((eM.symm (Pi.single _ v)).2)) t = _
          have he : eM.symm (Pi.single (Fin.castAdd kR a₀) v) =
              (Pi.single a₀ (D.castD hq0 v), 0) := by
            dsimp only [eM, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
              LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
              LinearEquiv.refl_apply]
            rw [hjl, map_zero]
          rw [he, Pi.add_apply, map_zero, Pi.zero_apply, add_zero]
        refine ⟨fun x y h => ?_,
          fun z => let ⟨v, hv⟩ := hbij.2 z; ⟨D.castD hq0 v, (hval v).symm.trans hv⟩⟩
        have h1 : D.castD hq0.symm x = D.castD hq0.symm y := hbij.1 (by
          change π (Pi.single _ _) t = π (Pi.single _ _) t
          rw [hval, hval, hcd_inv hq0.symm hq0 x, hcd_inv hq0.symm hq0 y]; exact h)
        simpa only [hcd_inv hq0.symm hq0] using congrArg (D.castD hq0) h1
      · -- `πR₀` is either `0` (`t + 1 ≠ p`) or `± fL_it (bf t)` with `bf t ≥ 1`, non-bijective.
        rcases hixR aR with ⟨hR, heqR⟩
        by_cases hlast : t.1 + 1 = p
        · intro hbij
          have htk : t.succ = Fin.last p := Fin.ext (by dsimp; omega)
          have hbt_le : bf t.castSucc ≤ l.1 + ap := by
            have := hbf_le t.castSucc; have := hap_pos t; rw [htk] at this; omega
          refine hfL_nb i ⟨l.1 + ap, hR⟩ (bf t.castSucc) hbt_le (hbp_pos t) ?_
          have hsingR : ∀ w : D.obj (Sum.inr (i, ⟨l.1 + ap, hR⟩)),
              eR.symm (Pi.single (M := fun c => D.obj (ixR c)) aR (eR (fun _ => w) aR)) =
                fun _ => w := fun w =>
            eR.injective (by rw [eR.apply_symm_apply]; ext c; cases hsubR.elim c aR; simp)
          have hcd_inv : ∀ {x y} (q1 : x = y) (q2 : y = x) (u : D.obj x),
              D.castD q2 (D.castD q1 u) = u := by rintro _ _ rfl q2 _; cases q2; rfl
          have hqR : ixR aR = mid (Fin.natAdd m₀ aR) :=
            (Fin.addCases_right (motive := fun _ => Fin e ⊕ (Fin e × Fin h)) aR).symm
          let liftR : D.obj (Sum.inr (i, ⟨l.1 + ap, hR⟩)) → D.obj (mid (Fin.natAdd m₀ aR)) :=
            fun w => D.castD hqR (eR (fun _ => w) aR)
          have hliftR_bij : Function.Bijective liftR :=
            ⟨fun x y hxy => by
              have he : eR (fun _ => x) aR = eR (fun _ => y) aR := by
                simpa only [liftR, hcd_inv hqR hqR.symm] using congrArg (D.castD hqR.symm) hxy
              have h2 : (fun _ : PLift (l.1 + ap < h) => x) =
                  (fun _ : PLift (l.1 + ap < h) => y) :=
                (hsingR x).symm.trans (by rw [he]; exact hsingR y)
              exact congrFun h2 ⟨hR⟩,
             fun z =>
              let z' : D.obj (ixR aR) := D.castD hqR.symm z
              ⟨eR.symm (Pi.single aR z') ⟨hR⟩, by
                dsimp only [liftR]
                rw [show (fun _ : PLift (l.1 + ap < h) => eR.symm (Pi.single aR z') ⟨hR⟩) =
                  eR.symm (Pi.single aR z') from funext fun _ => rfl,
                  eR.apply_symm_apply, Pi.single_eq_same, hcd_inv hqR.symm hqR z]⟩⟩
          have heqR' : ∀ w, πR₀ (fun _ => w) t =
              π (Pi.single (Fin.natAdd m₀ aR) (liftR w)) t := fun w => by
            have he : eM.symm (Pi.single (Fin.natAdd m₀ aR) (liftR w)) = (0, fun _ => w) := by
              dsimp only [eM, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
                LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
                LinearEquiv.refl_apply]
              rw [(D.joinPi_symm_single mid₀ ixR).2 aR (liftR w),
                hcd_inv hqR (Fin.addCases_right aR), hsingR w]
            change _ = (πM₀ (eM.symm _).1 + πR₀ (eM.symm _).2) t
            rw [he, Pi.add_apply, map_zero, Pi.zero_apply, zero_add]
          have hπR_bij : Function.Bijective (fun w : D.obj (Sum.inr (i, ⟨l.1 + ap, hR⟩)) =>
              πR₀ (fun _ => w) t) :=
            ⟨fun x y h => hliftR_bij.1 (hbij.1 (by
                change π (Pi.single _ (liftR x)) _ = π (Pi.single _ (liftR y)) _
                rw [← heqR' x, ← heqR' y]; exact h)),
             fun z => let ⟨v, hv⟩ := hbij.2 z; let ⟨w, hw⟩ := hliftR_bij.2 v
               ⟨w, (heqR' w).trans (hw ▸ hv)⟩⟩
          let eqT := castInr (u := (sh i (bf t.castSucc),
              ⟨l.1 + ap - bf t.castSucc, by
                have := hbf_le t.castSucc; have := hap_pos t; rw [htk] at this; omega⟩))
            (v := cokFn t)
            (Prod.ext rfl (Fin.ext (by
              have hafe : af t.succ = ap := congrArg af htk
              dsimp only [cokFn]; rw [hafe])))
          have hπR_val : ∀ w : D.obj (Sum.inr (i, ⟨l.1 + ap, hR⟩)),
              πR₀ (fun _ => w) t =
                eqT (sgn nLast (fL_it i ⟨l.1 + ap, hR⟩ (bf t.castSucc) hbt_le w)) := fun w => by
            dsimp only [πR₀, mkPiR, MeshTubeData.mkPiR, LinearMap.coe_mk, AddHom.coe_mk,
              eqT, castInr, fL_it, sgn]
            have hR' : l.1 + af ⟨p, Nat.lt_succ_self p⟩ < h := hR
            rw [dif_pos hlast, dif_pos hR']; cases nLast <;> rfl
          have h2 : Function.Bijective (fun w =>
              sgn nLast (fL_it i ⟨l.1 + ap, hR⟩ (bf t.castSucc) hbt_le w)) :=
            ⟨fun x y hxy => hπR_bij.1
              ((hπR_val x).trans ((congrArg eqT hxy).trans (hπR_val y).symm)),
             fun z => by
              rcases hπR_bij.2 (eqT z) with ⟨x, hx⟩
              exact ⟨x, eqT.injective ((hπR_val x).symm.trans hx)⟩⟩
          cases nLast
          · exact h2
          · exact ⟨fun x y h => h2.1 (by dsimp [sgn]; rw [h]),
              fun z => let ⟨x, hx⟩ := h2.2 (-z); ⟨x, neg_injective hx⟩⟩
        · intro hbij
          have hex_nz : ∃ z : D.obj (Sum.inr (cokFn t)), z ≠ 0 := by
            rcases (D.splitLocal (Sum.inr (cokFn t))).1.exists_pair_ne with ⟨f₁, f₂, hne⟩
            by_contra hall
            exact hne (LinearMap.ext fun z => by
              rw [Classical.not_not.mp fun h => hall ⟨z, h⟩, map_zero, map_zero])
          rcases hex_nz with ⟨z, hz⟩
          rcases hbij.2 z with ⟨v, hv⟩
          have h0v : π (Pi.single (Fin.natAdd m₀ aR) v) t = 0 := by
            have he : eM.symm (Pi.single (Fin.natAdd m₀ aR) v) =
                (0, eR.symm (Pi.single aR (D.castD (Fin.addCases_right aR) v))) := by
              dsimp only [eM, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
                LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_symm,
                LinearEquiv.refl_apply]
              rw [(D.joinPi_symm_single mid₀ ixR).2 aR v]
            change (πM₀ (eM.symm _).1 + πR₀ (eM.symm _).2) t = 0
            rw [he, Pi.add_apply, map_zero, Pi.zero_apply, zero_add]
            exact dif_neg hlast
          exact hz (h0v.symm.trans hv).symm
  exact hleftApprox

/-- Assembles a `SplitStableTube` from `MeshTubeData` under joint mesh injectivity. -/
noncomputable def MeshTubeData.toSplitStableTube {K A : Type u} [Field K] [Ring A]
    [Algebra K A] {e h : ℕ} (D : MeshTubeData K A e h)
    (hinj : ∀ (i : Fin e) (l : Fin h),
      let _ := fun x => D.instAG x; let _ := fun x => D.instModA x
      ∀ x : D.obj (Sum.inr (i, l)),
        (∀ hR : l.1 + 1 < h, D.fR i l ⟨l.1 + 1, hR⟩ rfl x = 0) →
        (∀ hL : 0 < l.1, D.fL i l hL x = 0) →
        (∀ j (hp : D.pMid (i, l) = some j), D.fP (i, l) j hp x = 0) → x = 0) :
    SplitStableTube K A e h := by
  exact
    { he := D.he, hh := D.hh, obj := D.obj, instAG := D.instAG, instModK := D.instModK,
      instModA := D.instModA, instTower := D.instTower, instFD := D.instFD,
      splitLocal := D.splitLocal, noniso := D.noniso, nonzeroHomToProj := D.nonzeroHomToProj,
      decomp := D.decomp, faithful_iff := D.faithful_iff, cartan_det := D.cartan_det,
      cartan_mesh := D.meshCartan hinj, radSeq := D.mkRadSeq hinj,
      leftApprox := D.mkLeftApprox hinj }

end Mathoverflow345357
