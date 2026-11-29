import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_692_aux

open BigOperators

def getI {α : Type*} (L : List α) (t : Fin L.length) : α := L[t.val]

section FieldLayer

abbrev Vec (s : ℕ) := Fin s → ZMod 3

def vecZero {s : ℕ} : Vec s := fun _ => 0

def vecOne {s : ℕ} : Vec s := fun u => if u.val = 0 then 1 else 0

def vecAdd {s : ℕ} (a b : Vec s) : Vec s := fun u => a u + b u

def vecSub {s : ℕ} (a b : Vec s) : Vec s := fun u => a u - b u

def vecScale {s : ℕ} (t : ZMod 3) (b : Vec s) : Vec s := fun u => t * b u

def vecMulTheta {s : ℕ} (hs : 0 < s) (c a : Vec s) : Vec s :=
  fun u => (if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0) +
    a ⟨s - 1, by omega⟩ * c u

def vecMulLoop {s : ℕ} (hs : 0 < s) (c a b : Vec s) : ℕ → Vec s → Vec s
  | 0, acc => acc
  | k + 1, acc =>
    let idx : Fin s := ⟨min k (s - 1), by omega⟩
    vecMulLoop hs c a b k (vecAdd (vecMulTheta hs c acc) (vecScale (a idx) b))

def vecMul {s : ℕ} (hs : 0 < s) (c a b : Vec s) : Vec s :=
  vecMulLoop hs c a b s vecZero

lemma exists_gf3_field (s : ℕ) (hs : 0 < s) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K)
      (e : Vec s ≃ K) (c : Vec s),
      Fintype.card K = 3 ^ s ∧
      e vecZero = 0 ∧
      e vecOne = 1 ∧
      (∀ a b, e (vecAdd a b) = e a + e b) ∧
      (∀ a b, e (vecSub a b) = e a - e b) ∧
      (∀ a b, e (vecMul hs c a b) = e a * e b) := by
  classical
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 s
  have hcard_nat : Nat.card K = 3 ^ s := GaloisField.card 3 s (Nat.ne_of_gt hs)
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard_nat]; positivity)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 ^ s := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard_nat
  let pb : PowerBasis (ZMod 3) K := Field.powerBasisOfFiniteOfSeparable (ZMod 3) K
  have hdim : pb.dim = s := by
    have h1 : Fintype.card K = Fintype.card (Fin pb.dim → ZMod 3) :=
      Fintype.card_congr pb.basis.equivFun.toEquiv
    rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact (Nat.pow_right_injective (by decide : 1 < 3) h1).symm
  let finEq : Fin s ≃ Fin pb.dim := finCongr hdim.symm
  let eLin : Vec s ≃ₗ[ZMod 3] K :=
    (LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) finEq.symm).trans pb.basis.equivFun.symm
  let e : Vec s ≃ K := eLin.toEquiv
  have he_apply : ∀ a : Vec s, e a = ∑ u : Fin s, (a u) • pb.gen ^ u.val := by
    intro a
    change pb.basis.equivFun.symm (fun i : Fin pb.dim => a (finEq.symm i)) = _
    rw [Module.Basis.equivFun_symm_apply]
    refine Fintype.sum_equiv finEq.symm _ _ fun i => ?_
    rw [PowerBasis.coe_basis]
    rfl
  let c : Vec s := e.symm (pb.gen ^ s)
  have hc : e c = pb.gen ^ s := e.apply_symm_apply _
  have he0 : e vecZero = 0 := by
    rw [he_apply]
    simp [vecZero]
  have he1 : e vecOne = 1 := by
    rw [he_apply]
    rw [Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
    · simp [vecOne]
    · intro u _ hu
      have hne : u.val ≠ 0 := fun h => hu (Fin.ext h)
      simp [vecOne, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have heAdd : ∀ a b, e (vecAdd a b) = e a + e b := fun a b => eLin.map_add a b
  have heSub : ∀ a b, e (vecSub a b) = e a - e b := fun a b => eLin.map_sub a b
  have heScale : ∀ (t : ZMod 3) (b : Vec s), e (vecScale t b) = t • e b := fun t b =>
    eLin.map_smul t b
  have heTheta : ∀ a : Vec s, e (vecMulTheta hs c a) = pb.gen * e a := by
    intro a
    rw [he_apply, he_apply, Finset.mul_sum]
    have hsplit : ∑ u : Fin s, (vecMulTheta hs c a u) • pb.gen ^ u.val =
        (∑ u : Fin s, (if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0) • pb.gen ^ u.val) +
        (∑ u : Fin s, (a ⟨s - 1, by omega⟩ * c u) • pb.gen ^ u.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [vecMulTheta]
      rw [add_smul]
    rw [hsplit]
    have hsecond : ∑ u : Fin s, (a ⟨s - 1, by omega⟩ * c u) • pb.gen ^ u.val =
        pb.gen * (a ⟨s - 1, by omega⟩ • pb.gen ^ (s - 1)) := by
      have h1 : ∑ u : Fin s, (a ⟨s - 1, by omega⟩ * c u) • pb.gen ^ u.val =
          a ⟨s - 1, by omega⟩ • ∑ u : Fin s, c u • pb.gen ^ u.val := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_smul]
      rw [h1, ← he_apply c, hc, Algebra.mul_smul_comm, mul_comm pb.gen (pb.gen ^ (s - 1)),
        ← pow_succ, Nat.sub_add_cancel hs]
    have hfirst_erase : ∑ u : Fin s,
          (if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0) • pb.gen ^ u.val =
        ∑ u ∈ Finset.univ.erase (⟨0, hs⟩ : Fin s),
          (if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0) • pb.gen ^ u.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hs⟩ : Fin s))]
      simp
    have hfirst : ∑ u ∈ Finset.univ.erase (⟨0, hs⟩ : Fin s),
          (if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0) • pb.gen ^ u.val =
        ∑ v ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
          pb.gen * (a v • pb.gen ^ v.val) := by
      refine Finset.sum_bij
        (fun u hu => ⟨u.val - 1, by have := u.isLt; omega⟩)
        ?_ ?_ ?_ ?_
      · intro u hu
        have hne : u ≠ ⟨0, hs⟩ := (Finset.mem_erase.mp hu).1
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have hu_lt := u.isLt
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        omega
      · intro u1 hu1 u2 hu2 hEq
        have hne1 : u1 ≠ ⟨0, hs⟩ := (Finset.mem_erase.mp hu1).1
        have hne2 : u2 ≠ ⟨0, hs⟩ := (Finset.mem_erase.mp hu2).1
        have hp1 : 0 < u1.val := Nat.pos_of_ne_zero (fun h => hne1 (Fin.ext h))
        have hp2 : 0 < u2.val := Nat.pos_of_ne_zero (fun h => hne2 (Fin.ext h))
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro v hv
        have hne : v ≠ ⟨s - 1, by omega⟩ := (Finset.mem_erase.mp hv).1
        have hv_lt := v.isLt
        have hv_ne : v.val ≠ s - 1 := fun h => hne (Fin.ext h)
        refine ⟨⟨v.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        omega
      · intro u hu
        have hne : u ≠ ⟨0, hs⟩ := (Finset.mem_erase.mp hu).1
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        simp only [hu_pos, ↓reduceDIte]
        rw [Algebra.mul_smul_comm, mul_comm pb.gen (pb.gen ^ (u.val - 1)), ← pow_succ,
          Nat.sub_add_cancel hu_pos]
    rw [hfirst_erase, hfirst, hsecond, add_comm]
    exact Finset.add_sum_erase Finset.univ (fun v : Fin s => pb.gen * (a v • pb.gen ^ v.val))
      (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin s))
  have heLoop : ∀ (a b : Vec s) (k : ℕ), k ≤ s → ∀ acc : Vec s,
      e (vecMulLoop hs c a b k acc) =
        pb.gen ^ k * e acc +
        (∑ u ∈ Finset.univ.filter (fun u : Fin s => u.val < k), a u • pb.gen ^ u.val) * e b := by
    intro a b k
    induction k with
    | zero =>
      intro _ acc
      simp [vecMulLoop]
    | succ k ih =>
      intro hks acc
      dsimp only [vecMulLoop]
      rw [ih (by omega)]
      have hmin : min k (s - 1) = k := Nat.min_eq_left (by omega)
      have hacc' : e (vecAdd (vecMulTheta hs c acc) (vecScale (a ⟨min k (s - 1), by omega⟩) b)) =
          pb.gen * e acc + a ⟨k, by omega⟩ • e b := by
        rw [heAdd, heTheta, heScale]
        have hidx : (⟨min k (s - 1), by omega⟩ : Fin s) = ⟨k, by omega⟩ := Fin.ext hmin
        rw [hidx]
      rw [hacc', mul_add, ← mul_assoc, ← pow_succ]
      have hfilt : Finset.univ.filter (fun u : Fin s => u.val < k + 1) =
          insert (⟨k, by omega⟩ : Fin s) (Finset.univ.filter (fun u : Fin s => u.val < k)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin s) ∉ Finset.univ.filter (fun u : Fin s => u.val < k) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, add_mul, add_assoc]
      congr 1
      rw [Algebra.mul_smul_comm, mul_comm (pb.gen ^ k) (e b), Algebra.smul_mul_assoc,
        mul_comm (e b) (pb.gen ^ k)]
  have heMul : ∀ a b, e (vecMul hs c a b) = e a * e b := by
    intro a b
    unfold vecMul
    rw [heLoop a b s le_rfl vecZero, he0, mul_zero, zero_add]
    have hfilt : Finset.univ.filter (fun u : Fin s => u.val < s) = Finset.univ := by
      ext u; simp
    rw [hfilt, ← he_apply a]
  exact ⟨K, inferInstance, inferInstance, e, c, hcard, he0, he1, heAdd, heSub, heMul⟩

lemma nonzero_poly_roots_le {K : Type} [Field K] [Fintype K] [DecidableEq K] {L : ℕ}
    (coeffs : Fin L → K) (hne : ∃ r : Fin L, coeffs r ≠ 0) :
    (Finset.univ.filter (fun α : K => ∑ r : Fin L, coeffs r * α ^ r.val = 0)).card ≤ L := by
  let P : Polynomial K := ∑ r : Fin L, Polynomial.C (coeffs r) * Polynomial.X ^ r.val
  have hPcoeff : ∀ k : ℕ, P.coeff k = if hk : k < L then coeffs ⟨k, hk⟩ else 0 := by
    intro k
    dsimp only [P]
    change Polynomial.lcoeff K k (∑ r : Fin L, Polynomial.C (coeffs r) * Polynomial.X ^ r.val) = _
    rw [map_sum]
    change ∑ r : Fin L, (Polynomial.C (coeffs r) * Polynomial.X ^ r.val).coeff k = _
    by_cases hk : k < L
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin L)]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro r _ hr
        have hne' : r.val ≠ k := fun h => hr (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro r _
      have hne' : r.val ≠ k := fun h => hk (h ▸ r.isLt)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne']
  have hPne : P ≠ 0 := by
    rcases hne with ⟨r, hr⟩
    intro h0
    have := congrArg (fun q : Polynomial K => q.coeff r.val) h0
    rw [hPcoeff, Polynomial.coeff_zero] at this
    simp only [r.isLt, ↓reduceDIte] at this
    exact hr this
  have hPdeg : P.natDegree ≤ L := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hPcoeff]
    have hnot : ¬ k < L := by omega
    simp [hnot]
  have hPeval : ∀ α : K, P.eval α = ∑ r : Fin L, coeffs r * α ^ r.val := by
    intro α
    dsimp only [P]
    change Polynomial.evalRingHom α (∑ r : Fin L, Polynomial.C (coeffs r) * Polynomial.X ^ r.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hsub : Finset.univ.filter (fun α : K => ∑ r : Fin L, coeffs r * α ^ r.val = 0) ⊆
      P.roots.toFinset := by
    intro α hα
    have hev : P.eval α = 0 := by
      rw [hPeval]
      exact (Finset.mem_filter.mp hα).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    exact hev
  calc
    (Finset.univ.filter (fun α : K => ∑ r : Fin L, coeffs r * α ^ r.val = 0)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ L := hPdeg

end FieldLayer

section CompilerLayer

def boolCol (b : Bool) : ZMod 3 := if b then 1 else 0

lemma perm_zmod3_affine (σ : Equiv.Perm (ZMod 3)) (a b c d : ZMod 3) :
    σ a + σ b = σ c + σ d ↔ a + b = c + d := by
  revert σ a b c d
  decide

lemma card_perm_zmod3 : Fintype.card (Equiv.Perm (ZMod 3)) = 6 := by
  rw [Fintype.card_perm, ZMod.card]
  decide

inductive RegInstr (E : Type) (R s : ℕ) where
  | rConst (dst : Fin R) (b : Bool)
  | rNot (r : Fin R)
  | rCopy (src dst : Fin R) (hne : src ≠ dst)
  | rAnd (r1 r2 : Fin R) (hne : r1 ≠ r2)
  | rReadIn (e : E) (d1 d2 : Fin R) (hne : d1 ≠ d2)
  | rFreeTrit (idx : Fin s) (d1 d2 : Fin R) (hne : d1 ≠ d2)

def RegInstr.readTarget {E : Type} {R s : ℕ} : RegInstr E R s → Option E
  | .rReadIn e _ _ _ => some e
  | _ => none

def RegInstr.freeTarget {E : Type} {R s : ℕ} : RegInstr E R s → Option (Fin s)
  | .rFreeTrit idx _ _ _ => some idx
  | _ => none

def RegInstr.slot0 {E : Type} {R s : ℕ} : RegInstr E R s → Fin R
  | .rConst dst _ => dst
  | .rNot r => r
  | .rCopy src _ _ => src
  | .rAnd r1 _ _ => r1
  | .rReadIn _ d1 _ _ => d1
  | .rFreeTrit _ d1 _ _ => d1

def RegInstr.slot1 {E : Type} {R s : ℕ} : RegInstr E R s → Option (Fin R)
  | .rConst _ _ => none
  | .rNot _ => none
  | .rCopy _ dst _ => some dst
  | .rAnd _ r2 _ => some r2
  | .rReadIn _ _ d2 _ => some d2
  | .rFreeTrit _ _ d2 _ => some d2

lemma RegInstr.slot0_ne_slot1 {E : Type} {R s : ℕ} (ins : RegInstr E R s) (r : Fin R)
    (h : ins.slot1 = some r) : ins.slot0 ≠ r := by
  cases ins with
  | rConst _ _ => simp [slot1] at h
  | rNot _ => simp [slot1] at h
  | rCopy src dst hne => simp [slot1] at h; subst h; exact hne
  | rAnd r1 r2 hne => simp [slot1] at h; subst h; exact hne
  | rReadIn _ d1 d2 hne => simp [slot1] at h; subst h; exact hne
  | rFreeTrit _ d1 d2 hne => simp [slot1] at h; subst h; exact hne

def execInstr {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (ins : RegInstr E R s) (st : Fin R → Bool) : Fin R → Bool :=
  match ins with
  | .rConst dst b => fun r => if r = dst then b else st r
  | .rNot r0 => fun r => if r = r0 then !(st r0) else st r
  | .rCopy src dst _ => fun r => if r = dst then st src else st r
  | .rAnd r1 r2 _ => fun r => if r = r1 then (st r1 && st r2) else st r
  | .rReadIn e d1 d2 _ =>
    fun r => if r = d1 then decide (x e = 1)
             else if r = d2 then decide (x e = 2)
             else st r
  | .rFreeTrit idx d1 d2 _ =>
    fun r => if r = d1 then decide (α idx = 1)
             else if r = d2 then decide (α idx = 2)
             else st r

def execProg {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (prog : List (RegInstr E R s)) (st : Fin R → Bool) : Fin R → Bool :=
  prog.foldl (fun acc ins => execInstr x α ins acc) st

lemma execProg_nil {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (st : Fin R → Bool) : execProg x α [] st = st := rfl

lemma execProg_cons {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (ins : RegInstr E R s) (prog : List (RegInstr E R s)) (st : Fin R → Bool) :
    execProg x α (ins :: prog) st = execProg x α prog (execInstr x α ins st) := rfl

lemma execProg_append {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (p1 p2 : List (RegInstr E R s)) (st : Fin R → Bool) :
    execProg x α (p1 ++ p2) st = execProg x α p2 (execProg x α p1 st) := by
  unfold execProg
  rw [List.foldl_append]

inductive VInt (T R : ℕ) where
  | pal (t : Fin (R + T + 1)) (k : ZMod 3)
  | initW (r : Fin R)
  | stepW (t : Fin T) (slot : Bool)
  | help (t : Fin T) (h : Fin 6)
  | branch
deriving DecidableEq

def VInt.toSum (T R : ℕ) : VInt T R ≃
    (Fin (R + T + 1) × ZMod 3) ⊕ Fin R ⊕ (Fin T × Bool) ⊕ (Fin T × Fin 6) ⊕ Unit where
  toFun
    | .pal t k => Sum.inl (t, k)
    | .initW r => Sum.inr (Sum.inl r)
    | .stepW t b => Sum.inr (Sum.inr (Sum.inl (t, b)))
    | .help t h => Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, h))))
    | .branch => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl (t, k) => .pal t k
    | Sum.inr (Sum.inl r) => .initW r
    | Sum.inr (Sum.inr (Sum.inl (t, b))) => .stepW t b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, h)))) => .help t h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .branch
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨t, k⟩ | r | ⟨t, b⟩ | ⟨t, h⟩ | ⟨⟩ <;> rfl

instance instFintypeVInt (T R : ℕ) : Fintype (VInt T R) :=
  Fintype.ofEquiv _ (VInt.toSum T R).symm

lemma card_VInt (T R : ℕ) : Fintype.card (VInt T R) = 4 * R + 11 * T + 4 := by
  rw [Fintype.card_congr (VInt.toSum T R)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool,
    Fintype.card_unit]
  omega

abbrev WireId (T R : ℕ) := Fin R ⊕ (Fin T × Bool)

def wireVert {E : Type} {T R : ℕ} : WireId T R → E ⊕ VInt T R
  | Sum.inl r => Sum.inr (.initW r)
  | Sum.inr (t, b) => Sum.inr (.stepW t b)

def curWireAt {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) :
    (k : ℕ) → k ≤ prog.length → Fin R → WireId prog.length R
  | 0, _, r => Sum.inl r
  | k + 1, hk, r =>
    let t : Fin prog.length := ⟨k, by omega⟩
    let ins := getI prog t
    if r = ins.slot0 then Sum.inr (t, false)
    else if ins.slot1 = some r then Sum.inr (t, true)
    else curWireAt prog k (by omega) r

def wireBorn {T R : ℕ} : WireId T R → ℕ
  | Sum.inl r => r.val
  | Sum.inr (t, _) => R + t.val

lemma wireBorn_curWireAt_lt {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) :
    ∀ (k : ℕ) (hk : k ≤ prog.length) (r : Fin R),
      wireBorn (curWireAt prog k hk r) < R + k := by
  intro k
  induction k with
  | zero =>
    intro _ r
    simp [curWireAt, wireBorn]
  | succ k ih =>
    intro hk r
    dsimp only [curWireAt]
    split_ifs
    · simp only [wireBorn]; omega
    · simp only [wireBorn]; omega
    · have := ih (by omega) r; omega

lemma curWireAt_injective {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) :
    ∀ (k : ℕ) (hk : k ≤ prog.length) (r1 r2 : Fin R),
      curWireAt prog k hk r1 = curWireAt prog k hk r2 → r1 = r2 := by
  intro k
  induction k with
  | zero =>
    intro _ r1 r2 h
    simp only [curWireAt, Sum.inl.injEq] at h
    exact h
  | succ k ih =>
    intro hk r1 r2 h
    dsimp only [curWireAt] at h
    by_cases h1 : r1 = (getI prog ⟨k, by omega⟩).slot0
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : r2 = (getI prog ⟨k, by omega⟩).slot0
      · exact h1.trans h2.symm
      · simp only [h2, ↓reduceIte] at h
        by_cases h2' : (getI prog ⟨k, by omega⟩).slot1 = some r2
        · simp only [h2', ↓reduceIte] at h; cases h
        · simp only [h2', ↓reduceIte] at h
          have hb := wireBorn_curWireAt_lt prog k (by omega) r2
          have hbw : R + k = wireBorn (curWireAt prog k (by omega) r2) := congrArg wireBorn h
          omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h1' : (getI prog ⟨k, by omega⟩).slot1 = some r1
      · by_cases h2 : r2 = (getI prog ⟨k, by omega⟩).slot0
        · simp only [h1', h2, ↓reduceIte] at h; cases h
        · by_cases h2' : (getI prog ⟨k, by omega⟩).slot1 = some r2
          · exact Option.some.inj (h1'.symm.trans h2')
          · have hne12 : some r1 ≠ some r2 := fun he => h2' (h1'.trans he)
            simp only [h1', h2, hne12, ↓reduceIte] at h
            have hb := wireBorn_curWireAt_lt prog k (by omega) r2
            have hbw : R + k = wireBorn (curWireAt prog k (by omega) r2) := congrArg wireBorn h
            omega
      · simp only [h1', ↓reduceIte] at h
        by_cases h2 : r2 = (getI prog ⟨k, by omega⟩).slot0
        · simp only [h2, ↓reduceIte] at h
          have hb := wireBorn_curWireAt_lt prog k (by omega) r1
          have hbw : wireBorn (curWireAt prog k (by omega) r1) = R + k := congrArg wireBorn h
          omega
        · simp only [h2, ↓reduceIte] at h
          by_cases h2' : (getI prog ⟨k, by omega⟩).slot1 = some r2
          · simp only [h2', ↓reduceIte] at h
            have hb := wireBorn_curWireAt_lt prog k (by omega) r1
            have hbw : wireBorn (curWireAt prog k (by omega) r1) = R + k := congrArg wireBorn h
            omega
          · simp only [h2', ↓reduceIte] at h
            exact ih (by omega) r1 r2 h

lemma curWireAt_ne_after_overwrite {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (t : Fin prog.length) (r0 : Fin R)
    (hw : r0 = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r0) :
    ∀ (k : ℕ) (hk : k ≤ prog.length), t.val < k → ∀ r : Fin R,
      curWireAt prog k hk r ≠ curWireAt prog t.val (by omega) r0 := by
  intro k
  induction k with
  | zero => intro _ hlt; omega
  | succ k ih =>
    intro hk htk r heq
    have hb0 := wireBorn_curWireAt_lt prog t.val (by omega) r0
    dsimp only [curWireAt] at heq
    by_cases h1 : r = (getI prog ⟨k, by omega⟩).slot0
    · simp only [h1, ↓reduceIte] at heq
      have hbw : R + k = wireBorn (curWireAt prog t.val (by omega) r0) := congrArg wireBorn heq
      omega
    · simp only [h1, ↓reduceIte] at heq
      by_cases h2 : (getI prog ⟨k, by omega⟩).slot1 = some r
      · simp only [h2, ↓reduceIte] at heq
        have hbw : R + k = wireBorn (curWireAt prog t.val (by omega) r0) := congrArg wireBorn heq
        omega
      · simp only [h2, ↓reduceIte] at heq
        by_cases hkt : k = t.val
        · have hteq : (⟨k, by omega⟩ : Fin prog.length) = t := Fin.ext hkt
          have heq' : curWireAt prog t.val (by omega) r = curWireAt prog t.val (by omega) r0 := by
            subst hkt; exact heq
          have hr : r = r0 := curWireAt_injective prog t.val (by omega) r r0 heq'
          subst hr
          rw [hteq] at h1 h2
          rcases hw with h0 | h1'
          · exact h1 h0
          · exact h2 h1'
        · exact ih (by omega) (by omega) r heq

def forceP0 {E : Type} {T R : ℕ} (t : Fin (R + T + 1)) (v : E ⊕ VInt T R) :
    List ((E ⊕ VInt T R) × (E ⊕ VInt T R)) :=
  [(v, Sum.inr (.pal t 1)), (v, Sum.inr (.pal t 2))]

def palCopyEdges {E : Type} {T R : ℕ} (t : ℕ) (ht : t < R + T) :
    List ((E ⊕ VInt T R) × (E ⊕ VInt T R)) :=
  let p : ZMod 3 → E ⊕ VInt T R := fun k => Sum.inr (.pal ⟨t, by omega⟩ k)
  let q : ZMod 3 → E ⊕ VInt T R := fun k => Sum.inr (.pal ⟨t + 1, by omega⟩ k)
  [(q 0, p 1), (q 0, p 2), (q 1, p 0), (q 1, p 2), (q 2, p 0), (q 2, p 1)]

def initTriEdges {E : Type} {T R : ℕ} : List ((E ⊕ VInt T R) × (E ⊕ VInt T R)) :=
  let p : ZMod 3 → E ⊕ VInt T R := fun k => Sum.inr (.pal ⟨0, by omega⟩ k)
  [(p 0, p 1), (p 0, p 2), (p 1, p 2)]

def initStepEdges {E : Type} {T R : ℕ} (r : Fin R) :
    List ((E ⊕ VInt T R) × (E ⊕ VInt T R)) :=
  palCopyEdges r.val (by omega) ++
    forceP0 ⟨r.val, by omega⟩ (Sum.inr (.initW r))

def progStepEdges {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (t : Fin prog.length) :
    List ((E ⊕ VInt prog.length R) × (E ⊕ VInt prog.length R)) :=
  let g : Fin (R + prog.length + 1) := ⟨R + t.val, by omega⟩
  let p : ZMod 3 → E ⊕ VInt prog.length R := fun k => Sum.inr (.pal g k)
  let w0 : E ⊕ VInt prog.length R := Sum.inr (.stepW t false)
  let w1 : E ⊕ VInt prog.length R := Sum.inr (.stepW t true)
  let h : Fin 6 → E ⊕ VInt prog.length R := fun i => Sum.inr (.help t i)
  let fH (i : Fin 6) := forceP0 g (h i)
  let copyP := palCopyEdges (R + t.val) (by omega)
  match getI prog t with
  | .rConst _ b =>
    copyP ++
    [(w0, p 2), (w0, p (if b then 0 else 1))] ++
    forceP0 g w1 ++ fH 0 ++ fH 1 ++ fH 2 ++ fH 3 ++ fH 4 ++ fH 5
  | .rNot r =>
    let old := wireVert (curWireAt prog t.val (by omega) r)
    copyP ++
    [(w0, p 2), (w0, old)] ++
    forceP0 g w1 ++ fH 0 ++ fH 1 ++ fH 2 ++ fH 3 ++ fH 4 ++ fH 5
  | .rCopy src _ _ =>
    let old := wireVert (curWireAt prog t.val (by omega) src)
    copyP ++
    [(h 0, p 2), (h 0, old), (w0, p 2), (w0, h 0), (w1, p 2), (w1, h 0)] ++
    fH 1 ++ fH 2 ++ fH 3 ++ fH 4 ++ fH 5
  | .rAnd r1 r2 _ =>
    let o1 := wireVert (curWireAt prog t.val (by omega) r1)
    let o2 := wireVert (curWireAt prog t.val (by omega) r2)
    copyP ++
    [(h 0, p 2), (h 0, o2), (w1, p 2), (w1, h 0),
     (w0, p 2), (h 1, p 0), (h 1, o1), (h 1, w0),
     (h 2, o2), (h 2, w0), (h 3, p 1), (h 3, o1),
     (h 1, h 2), (h 1, h 3)] ++
    fH 4 ++ fH 5
  | .rReadIn e _ _ _ =>
    let x := Sum.inl e
    copyP ++
    [(w0, p 2), (w1, p 2),
     (h 0, p 1), (h 0, x), (h 1, p 2), (h 1, x), (h 1, w0), (h 0, h 1),
     (h 2, p 0), (h 2, w1), (h 3, p 0), (h 3, x), (h 4, p 1), (h 4, x), (h 4, w1),
     (h 2, h 3), (h 2, h 4)] ++
    fH 5
  | .rFreeTrit _ _ _ _ =>
    let x := h 5
    copyP ++
    [(w0, p 2), (w1, p 2),
     (h 0, p 1), (h 0, x), (h 1, p 2), (h 1, x), (h 1, w0), (h 0, h 1),
     (h 2, p 0), (h 2, w1), (h 3, p 0), (h 3, x), (h 4, p 1), (h 4, x), (h 4, w1),
     (h 2, h 3), (h 2, h 4)]

def branchEdges {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R) :
    List ((E ⊕ VInt prog.length R) × (E ⊕ VInt prog.length R)) :=
  let lastT : Fin (R + prog.length + 1) := ⟨R + prog.length, by omega⟩
  let okW := wireVert (curWireAt prog prog.length le_rfl outReg)
  [(Sum.inr .branch, okW), (Sum.inr .branch, Sum.inr (.pal lastT 1))]

def stepEdgeList {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R)
    (j : Fin (R + prog.length + 1)) :
    List ((E ⊕ VInt prog.length R) × (E ⊕ VInt prog.length R)) :=
  (if j.val = 0 then initTriEdges else []) ++
  (if hj1 : j.val < R then initStepEdges ⟨j.val, hj1⟩
   else if hj2 : j.val < R + prog.length then
     progStepEdges prog ⟨j.val - R, by omega⟩
   else branchEdges prog outReg)

lemma stepEdgeList_length_le {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R)
    (j : Fin (R + prog.length + 1)) : (stepEdgeList prog outReg j).length ≤ 30 := by
  unfold stepEdgeList
  rw [List.length_append]
  have h1 : (if j.val = 0 then (initTriEdges (E := E) (T := prog.length) (R := R)) else []).length ≤ 3 := by
    split_ifs <;> simp [initTriEdges]
  have h2 : (if hj1 : j.val < R then initStepEdges ⟨j.val, hj1⟩
      else if hj2 : j.val < R + prog.length then progStepEdges prog ⟨j.val - R, by omega⟩
      else branchEdges prog outReg).length ≤ 27 := by
    split_ifs with hj1 hj2
    · simp [initStepEdges, palCopyEdges, forceP0]
    · unfold progStepEdges
      cases getI prog ⟨j.val - R, by omega⟩ <;> simp [palCopyEdges, forceP0]
    · simp [branchEdges]
  omega

def compiledGraph {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R) :
    SimpleGraph (E ⊕ VInt prog.length R) where
  Adj u v := u ≠ v ∧ ∃ j : Fin (R + prog.length + 1),
    (u, v) ∈ stepEdgeList prog outReg j ∨ (v, u) ∈ stepEdgeList prog outReg j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_edgeFinset_compiledGraph {E : Type} [Fintype E] {R s : ℕ}
    (prog : List (RegInstr E R s)) (outReg : Fin R)
    [DecidableRel (compiledGraph prog outReg).Adj] :
    (compiledGraph prog outReg).edgeFinset.card ≤ 30 * (R + prog.length + 1) := by
  classical
  let S : Finset (Sym2 (E ⊕ VInt prog.length R)) :=
    Finset.univ.biUnion (fun j : Fin (R + prog.length + 1) =>
      ((stepEdgeList prog outReg j).map (fun p => s(p.1, p.2))).toFinset)
  have hsub : (compiledGraph prog outReg).edgeFinset ⊆ S := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases he.2 with ⟨j, hj | hj⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, v), hj, rfl⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, u), hj, Sym2.eq_swap⟩)⟩
  calc
    (compiledGraph prog outReg).edgeFinset.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin (R + prog.length + 1),
        (((stepEdgeList prog outReg j).map (fun p => s(p.1, p.2))).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin (R + prog.length + 1), 30 := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        (((stepEdgeList prog outReg j).map (fun p => s(p.1, p.2))).toFinset).card
          ≤ ((stepEdgeList prog outReg j).map (fun p => s(p.1, p.2))).length :=
            List.toFinset_card_le _
        _ = (stepEdgeList prog outReg j).length := List.length_map _
        _ ≤ 30 := stepEdgeList_length_le prog outReg j
    _ = 30 * (R + prog.length + 1) := by simp [mul_comm]

def wireDeadPred {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (w : WireId prog.length R) (t : Fin prog.length) : Bool :=
  let ins := getI prog t
  decide (curWireAt prog t.val (by omega) ins.slot0 = w) ||
  match ins.slot1 with
  | some r1 => decide (curWireAt prog t.val (by omega) r1 = w)
  | none => false

def wireDead {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (w : WireId prog.length R) : ℕ :=
  match (List.finRange prog.length).find? (wireDeadPred prog w) with
  | some t => R + t.val
  | none =>
    match w with
    | Sum.inl _ => R + prog.length
    | Sum.inr (t, b) =>
      if b = true ∧ (getI prog t).slot1 = none then R + t.val
      else R + prog.length

lemma wireBorn_le_wireDead {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (w : WireId prog.length R) : wireBorn w ≤ wireDead prog w := by
  unfold wireDead
  cases hf : (List.finRange prog.length).find? (wireDeadPred prog w) with
  | some t =>
    have hsat := List.find?_some hf
    simp only [wireDeadPred, Bool.or_eq_true, decide_eq_true_eq] at hsat
    rcases hsat with h0 | h1
    · have hb := wireBorn_curWireAt_lt prog t.val (by omega) (getI prog t).slot0
      rw [h0] at hb
      dsimp only
      omega
    · cases hs1 : (getI prog t).slot1 with
      | none => simp [hs1] at h1
      | some r1 =>
        simp only [hs1, decide_eq_true_eq] at h1
        have hb := wireBorn_curWireAt_lt prog t.val (by omega) r1
        rw [h1] at hb
        dsimp only
        omega
  | none =>
    cases w with
    | inl r =>
      simp only [wireBorn]
      have := r.isLt
      omega
    | inr tb =>
      rcases tb with ⟨t, b⟩
      simp only [wireBorn]
      have := t.isLt
      split_ifs <;> omega

lemma wireDead_le {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (w : WireId prog.length R) : wireDead prog w ≤ R + prog.length := by
  unfold wireDead
  cases hf : (List.finRange prog.length).find? (wireDeadPred prog w) with
  | some t => have := t.isLt; dsimp only; omega
  | none =>
    cases w with
    | inl _ => dsimp only; omega
    | inr tb =>
      rcases tb with ⟨t, b⟩
      have := t.isLt
      dsimp only
      split_ifs <;> omega

lemma curWireAt_eq_stepW_slot1_some {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (k : ℕ) (hk : k ≤ prog.length) (r : Fin R) (t : Fin prog.length)
    (heq : curWireAt prog k hk r = Sum.inr (t, true)) :
    (getI prog t).slot1 ≠ none := by
  induction k with
  | zero => simp [curWireAt] at heq
  | succ k ih =>
    dsimp only [curWireAt] at heq
    split_ifs at heq with h1 h2
    · cases heq
    · have ht : (⟨k, by omega⟩ : Fin prog.length) = t := by
        cases heq; rfl
      subst ht
      simp [h2]
    · exact ih (by omega) heq

lemma wireDead_of_overwrite {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (t : Fin prog.length) (r : Fin R)
    (hw : r = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r) :
    wireDead prog (curWireAt prog t.val (by omega) r) = R + t.val := by
  let w := curWireAt prog t.val (by omega) r
  have hpt : wireDeadPred prog w t = true := by
    simp only [wireDeadPred, Bool.or_eq_true, decide_eq_true_eq]
    rcases hw with h0 | h1
    · left; rw [← h0]
    · right; rw [h1]; simp [w]
  have huniq : ∀ t' : Fin prog.length, wireDeadPred prog w t' = true → t' = t := by
    intro t' hpt'
    simp only [wireDeadPred, Bool.or_eq_true, decide_eq_true_eq] at hpt'
    have hcases : ∃ r', (r' = (getI prog t').slot0 ∨ (getI prog t').slot1 = some r') ∧
        curWireAt prog t'.val (by omega) r' = w := by
      rcases hpt' with h0 | h1
      · exact ⟨(getI prog t').slot0, Or.inl rfl, h0⟩
      · cases hs1 : (getI prog t').slot1 with
        | none => simp [hs1] at h1
        | some r1 =>
          simp only [hs1, decide_eq_true_eq] at h1
          exact ⟨r1, Or.inr rfl, h1⟩
    rcases hcases with ⟨r', hr', hEq⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact curWireAt_ne_after_overwrite prog t' r' hr' t.val (by omega) hlt r hEq.symm
    · exact curWireAt_ne_after_overwrite prog t r hw t'.val (by omega) hgt r' hEq
  unfold wireDead
  cases hf : (List.finRange prog.length).find? (wireDeadPred prog w) with
  | some t' =>
    have := huniq t' (List.find?_some hf)
    subst this
    rfl
  | none =>
    have hnone := List.find?_eq_none.mp hf t (List.mem_finRange t)
    exact absurd hpt hnone

lemma wireDead_of_final {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (r : Fin R) :
    wireDead prog (curWireAt prog prog.length le_rfl r) = R + prog.length := by
  let w := curWireAt prog prog.length le_rfl r
  have hnone : (List.finRange prog.length).find? (wireDeadPred prog w) = none := by
    rw [List.find?_eq_none]
    intro t' _ hpt'
    simp only [wireDeadPred, Bool.or_eq_true, decide_eq_true_eq] at hpt'
    rcases hpt' with h0 | h1
    · exact curWireAt_ne_after_overwrite prog t' (getI prog t').slot0 (Or.inl rfl)
        prog.length le_rfl t'.isLt r h0.symm
    · cases hs1 : (getI prog t').slot1 with
      | none => simp [hs1] at h1
      | some r1 =>
        simp only [hs1, decide_eq_true_eq] at h1
        exact curWireAt_ne_after_overwrite prog t' r1 (Or.inr hs1)
          prog.length le_rfl t'.isLt r h1.symm
  unfold wireDead
  rw [show (List.finRange prog.length).find? (wireDeadPred prog (curWireAt prog prog.length le_rfl r)) = none from hnone]
  cases hw : curWireAt prog prog.length le_rfl r with
  | inl _ => rfl
  | inr tb =>
    rcases tb with ⟨t, b⟩
    dsimp only
    split_ifs with hif
    · rcases hif with ⟨rfl, hs1⟩
      exact absurd hs1 (curWireAt_eq_stepW_slot1_some prog prog.length le_rfl r t hw)
    · rfl

lemma curWireAt_interval {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (t : Fin prog.length) (r : Fin R)
    (hw : r = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r) :
    wireBorn (curWireAt prog t.val (by omega) r) ≤ R + t.val ∧
    R + t.val ≤ wireDead prog (curWireAt prog t.val (by omega) r) := by
  constructor
  · have := wireBorn_curWireAt_lt prog t.val (by omega) r; omega
  · rw [wireDead_of_overwrite prog t r hw]

lemma curWireAt_active_at {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (w : WireId prog.length R) (j : ℕ) (hj1 : wireBorn w < j) (hj2 : j ≤ wireDead prog w) :
    ∃ r : Fin R, curWireAt prog (j - R) (by
      have := wireDead_le prog w; omega) r = w := by
  have hstep_inv : ∀ (k : ℕ) (hk : k ≤ prog.length),
      wireBorn w < R + k → R + k ≤ wireDead prog w →
      ∃ r : Fin R, curWireAt prog k hk r = w := by
    intro k
    induction k with
    | zero =>
      intro _ h1 _
      cases w with
      | inl r => exact ⟨r, rfl⟩
      | inr tb => simp [wireBorn] at h1
    | succ k ih =>
      intro hk h1 h2
      by_cases hprev : wireBorn w < R + k
      · obtain ⟨r, hr⟩ := ih (by omega) hprev (by omega)
        have hnotov : ¬ (r = (getI prog ⟨k, by omega⟩).slot0 ∨
            (getI prog ⟨k, by omega⟩).slot1 = some r) := by
          intro hov
          have hd := wireDead_of_overwrite prog ⟨k, by omega⟩ r hov
          rw [hr] at hd
          dsimp only at hd
          omega
        refine ⟨r, ?_⟩
        dsimp only [curWireAt]
        have h0 : r ≠ (getI prog ⟨k, by omega⟩).slot0 := fun h => hnotov (Or.inl h)
        have h1' : (getI prog ⟨k, by omega⟩).slot1 ≠ some r := fun h => hnotov (Or.inr h)
        simp only [h0, h1', ↓reduceIte]
        exact hr
      · cases w with
        | inl r =>
          simp only [wireBorn] at hprev
          have := r.isLt
          omega
        | inr tb =>
          rcases tb with ⟨t, b⟩
          simp only [wireBorn] at h1 hprev
          have htk_val : t.val = k := by omega
          have htk : t = ⟨k, by omega⟩ := Fin.ext htk_val
          rw [htk] at h2 ⊢
          cases b with
          | false =>
            refine ⟨(getI prog ⟨k, by omega⟩).slot0, ?_⟩
            simp [curWireAt]
          | true =>
            cases hs1 : (getI prog ⟨k, by omega⟩).slot1 with
            | none =>
              have hdead : wireDead prog (Sum.inr (⟨k, by omega⟩, true)) = R + k := by
                unfold wireDead
                cases hf : (List.finRange prog.length).find? _ with
                | some t' =>
                  have hsat := List.find?_some hf
                  simp only [wireDeadPred, Bool.or_eq_true, decide_eq_true_eq] at hsat
                  rcases hsat with h0 | h1'
                  · exact absurd hs1 (curWireAt_eq_stepW_slot1_some prog t'.val (by omega) _ _ h0)
                  · cases hs1' : (getI prog t').slot1 with
                    | none => simp [hs1'] at h1'
                    | some r1 =>
                      simp only [hs1', decide_eq_true_eq] at h1'
                      exact absurd hs1 (curWireAt_eq_stepW_slot1_some prog t'.val (by omega) _ _ h1')
                | none => simp [hs1]
              rw [hdead] at h2
              omega
            | some r1 =>
              refine ⟨r1, ?_⟩
              have hne : r1 ≠ (getI prog ⟨k, by omega⟩).slot0 :=
                ((getI prog ⟨k, by omega⟩).slot0_ne_slot1 r1 hs1).symm
              simp [curWireAt, hne, hs1]
  have hdl := wireDead_le prog w
  by_cases hjR : j ≤ R
  · have hzero : j - R = 0 := by omega
    cases w with
    | inl r =>
      refine ⟨r, ?_⟩
      simp only [hzero, curWireAt]
    | inr tb =>
      simp only [wireBorn] at hj1
      omega
  · have h1' : wireBorn w < R + (j - R) := by omega
    have h2' : R + (j - R) ≤ wireDead prog w := by omega
    exact hstep_inv (j - R) (by omega) h1' h2'

def vertLo {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (markT : E → Fin prog.length) :
    E ⊕ VInt prog.length R → ℕ
  | Sum.inl e => R + (markT e).val
  | Sum.inr (.pal t _) => if t.val = 0 then 0 else t.val - 1
  | Sum.inr (.initW r) => wireBorn (T := prog.length) (R := R) (Sum.inl r)
  | Sum.inr (.stepW t b) => wireBorn (T := prog.length) (R := R) (Sum.inr (t, b))
  | Sum.inr (.help t _) => R + t.val
  | Sum.inr .branch => R + prog.length

def vertHi {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (markT : E → Fin prog.length) :
    E ⊕ VInt prog.length R → ℕ
  | Sum.inl e => R + (markT e).val
  | Sum.inr (.pal t _) => t.val
  | Sum.inr (.initW r) => wireDead prog (Sum.inl r)
  | Sum.inr (.stepW t b) => wireDead prog (Sum.inr (t, b))
  | Sum.inr (.help t _) => R + t.val
  | Sum.inr .branch => R + prog.length

lemma vertLo_le_vertHi {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (v : E ⊕ VInt prog.length R) :
    vertLo prog markT v ≤ vertHi prog markT v := by
  rcases v with e | v
  · exact le_rfl
  · cases v with
    | pal t _ => simp only [vertLo, vertHi]; split_ifs <;> omega
    | initW r => exact wireBorn_le_wireDead prog (Sum.inl r)
    | stepW t b => exact wireBorn_le_wireDead prog (Sum.inr (t, b))
    | help t _ => exact le_rfl
    | branch => exact le_rfl

lemma vertHi_le {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (v : E ⊕ VInt prog.length R) :
    vertHi prog markT v ≤ R + prog.length := by
  rcases v with e | v
  · have := (markT e).isLt; simp only [vertHi]; omega
  · cases v with
    | pal t _ => have := t.isLt; simp only [vertHi]; omega
    | initW r => exact wireDead_le prog (Sum.inl r)
    | stepW t b => exact wireDead_le prog (Sum.inr (t, b))
    | help t _ => have := t.isLt; simp only [vertHi]; omega
    | branch => exact le_rfl

def compiledBag {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (j : Fin (R + prog.length + 1)) :
    Finset (E ⊕ VInt prog.length R) :=
  Finset.univ.filter (fun v => vertLo prog markT v ≤ j.val ∧ j.val ≤ vertHi prog markT v)

lemma mem_compiledBag_iff {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (j : Fin (R + prog.length + 1))
    (v : E ⊕ VInt prog.length R) :
    v ∈ compiledBag prog markT j ↔ vertLo prog markT v ≤ j.val ∧ j.val ≤ vertHi prog markT v := by
  simp [compiledBag]

lemma compiledBag_cover {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (v : E ⊕ VInt prog.length R) :
    ∃ j : Fin (R + prog.length + 1), v ∈ compiledBag prog markT j := by
  have h1 := vertLo_le_vertHi prog markT v
  have h2 := vertHi_le prog markT v
  refine ⟨⟨vertLo prog markT v, by omega⟩, ?_⟩
  rw [mem_compiledBag_iff]
  exact ⟨le_rfl, h1⟩

lemma compiledBag_running {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length)
    (i j k : Fin (R + prog.length + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (v : E ⊕ VInt prog.length R)
    (hi : v ∈ compiledBag prog markT i) (hk : v ∈ compiledBag prog markT k) :
    v ∈ compiledBag prog markT j := by
  rw [mem_compiledBag_iff] at hi hk ⊢
  have h1 : i.val ≤ j.val := hij
  have h2 : j.val ≤ k.val := hjk
  omega

lemma compiledBag_inl_iff {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (e : E) (j : Fin (R + prog.length + 1)) :
    Sum.inl e ∈ compiledBag prog markT j ↔
      j = ⟨R + (markT e).val, by have := (markT e).isLt; omega⟩ := by
  rw [mem_compiledBag_iff]
  simp only [vertLo, vertHi, Fin.ext_iff]
  omega

lemma compiledBag_card_le {E : Type} [Fintype E] [DecidableEq E] {R s : ℕ}
    (prog : List (RegInstr E R s))
    (markT : E → Fin prog.length) (hmarkInj : Function.Injective markT)
    (j : Fin (R + prog.length + 1)) :
    (compiledBag prog markT j).card ≤ R + 17 := by
  let S_in : Finset (E ⊕ VInt prog.length R) :=
    (Finset.univ.filter (fun e : E => R + (markT e).val = j.val)).image Sum.inl
  let S_pal : Finset (E ⊕ VInt prog.length R) :=
    ((Finset.univ : Finset (ZMod 3)).image (fun k => Sum.inr (.pal j k))) ∪
    (if hj : j.val + 1 < R + prog.length + 1 then
      (Finset.univ : Finset (ZMod 3)).image (fun k => Sum.inr (.pal ⟨j.val + 1, hj⟩ k))
     else ∅)
  let S_help : Finset (E ⊕ VInt prog.length R) :=
    if hj : R ≤ j.val ∧ j.val < R + prog.length then
      (Finset.univ : Finset (Fin 6)).image (fun i => Sum.inr (.help ⟨j.val - R, by omega⟩ i))
    else ∅
  let S_br : Finset (E ⊕ VInt prog.length R) := {Sum.inr .branch}
  let S_born : Finset (E ⊕ VInt prog.length R) :=
    (if hj : j.val < R then {Sum.inr (.initW ⟨j.val, hj⟩)} else ∅) ∪
    (if hj : R ≤ j.val ∧ j.val < R + prog.length then
      {Sum.inr (.stepW ⟨j.val - R, by omega⟩ false),
       Sum.inr (.stepW ⟨j.val - R, by omega⟩ true)}
     else ∅)
  let S_active : Finset (E ⊕ VInt prog.length R) :=
    (Finset.univ : Finset (Fin R)).image (fun r =>
      wireVert (curWireAt prog (j.val - R) (by have := j.isLt; omega) r))
  have hsub : compiledBag prog markT j ⊆
      S_in ∪ S_pal ∪ S_help ∪ S_br ∪ S_born ∪ S_active := by
    intro v hv
    rw [mem_compiledBag_iff] at hv
    rcases v with e | v
    · simp only [vertLo, vertHi] at hv
      have heq : R + (markT e).val = j.val := by omega
      apply Finset.mem_union_left; apply Finset.mem_union_left
      apply Finset.mem_union_left; apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩
    · cases v with
      | pal t k =>
        simp only [vertLo, vertHi] at hv
        apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_right
        by_cases ht : t = j
        · subst ht
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        · have ht_val : t.val = j.val + 1 := by
            have hne : t.val ≠ j.val := fun h => ht (Fin.ext h)
            split_ifs at hv <;> omega
          have hj : j.val + 1 < R + prog.length + 1 := by have := t.isLt; omega
          apply Finset.mem_union_right
          simp only [hj, ↓reduceDIte]
          refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
          congr 2; exact Fin.ext ht_val.symm
      | initW r =>
        simp only [vertLo, vertHi] at hv
        by_cases hlt : wireBorn (T := prog.length) (R := R) (Sum.inl r) < j.val
        · apply Finset.mem_union_right
          obtain ⟨r0, hr0⟩ := curWireAt_active_at prog (Sum.inl r) j.val hlt hv.2
          refine Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, ?_⟩
          rw [hr0]; rfl
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          have hrj : r.val = j.val := by simp [wireBorn] at hv hlt; omega
          have hj : j.val < R := by have := r.isLt; omega
          apply Finset.mem_union_left
          simp only [hj, ↓reduceDIte, Finset.mem_singleton]
          congr 2; exact Fin.ext hrj
      | stepW t b =>
        simp only [vertLo, vertHi] at hv
        by_cases hlt : wireBorn (T := prog.length) (R := R) (Sum.inr (t, b)) < j.val
        · apply Finset.mem_union_right
          obtain ⟨r0, hr0⟩ := curWireAt_active_at prog (Sum.inr (t, b)) j.val hlt hv.2
          refine Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, ?_⟩
          rw [hr0]; rfl
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          have htj : R + t.val = j.val := by simp [wireBorn] at hv hlt; omega
          have hj : R ≤ j.val ∧ j.val < R + prog.length := by have := t.isLt; omega
          apply Finset.mem_union_right
          simp only [hj, and_self, ↓reduceDIte]
          have hteq : t = ⟨j.val - R, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hteq]
          cases b <;> simp
      | help t i =>
        simp only [vertLo, vertHi] at hv
        apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_right
        have hj : R ≤ j.val ∧ j.val < R + prog.length := by have := t.isLt; omega
        simp only [S_help, hj, and_self, ↓reduceDIte]
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        congr 2; exact Fin.ext (by dsimp only; omega)
      | branch =>
        apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp [S_br]
  have hSin : S_in.card ≤ 1 := by
    have hfilt : (Finset.univ.filter (fun e : E => R + (markT e).val = j.val)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      exact hmarkInj (Fin.ext (by omega))
    exact le_trans Finset.card_image_le hfilt
  have hSpal : S_pal.card ≤ 6 := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : ((Finset.univ : Finset (ZMod 3)).image (fun k =>
        (Sum.inr (.pal j k) : E ⊕ VInt prog.length R))).card ≤ 3 :=
      le_trans Finset.card_image_le (by simp)
    have h2 : (if hj : j.val + 1 < R + prog.length + 1 then
        ((Finset.univ : Finset (ZMod 3)).image (fun k =>
          (Sum.inr (.pal ⟨j.val + 1, hj⟩ k) : E ⊕ VInt prog.length R)))
        else ∅).card ≤ 3 := by
      split_ifs
      · exact le_trans Finset.card_image_le (by simp)
      · simp
    omega
  have hShelp : S_help.card ≤ 6 := by
    dsimp only [S_help]
    split_ifs
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hSbr : S_br.card ≤ 1 := by simp [S_br]
  have hSborn : S_born.card ≤ 3 := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : (if hj : j.val < R then
        ({Sum.inr (.initW ⟨j.val, hj⟩)} : Finset (E ⊕ VInt prog.length R)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if hj : R ≤ j.val ∧ j.val < R + prog.length then
        ({Sum.inr (.stepW ⟨j.val - R, by omega⟩ false),
          Sum.inr (.stepW ⟨j.val - R, by omega⟩ true)} : Finset (E ⊕ VInt prog.length R))
        else ∅).card ≤ 2 := by
      split_ifs
      · exact Finset.card_le_two
      · simp
    omega
  have hSact : S_active.card ≤ R := le_trans Finset.card_image_le (by simp)
  have hu1 := Finset.card_union_le (S_in ∪ S_pal ∪ S_help ∪ S_br ∪ S_born) S_active
  have hu2 := Finset.card_union_le (S_in ∪ S_pal ∪ S_help ∪ S_br) S_born
  have hu3 := Finset.card_union_le (S_in ∪ S_pal ∪ S_help) S_br
  have hu4 := Finset.card_union_le (S_in ∪ S_pal) S_help
  have hu5 := Finset.card_union_le S_in S_pal
  have hcard_le := Finset.card_le_card hsub
  omega

lemma stepEdgeList_in_bag {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (outReg : Fin R) (markT : E → Fin prog.length)
    (hmark : ∀ (t : Fin prog.length) (e : E), (getI prog t).readTarget = some e → markT e = t)
    (j : Fin (R + prog.length + 1)) (u v : E ⊕ VInt prog.length R)
    (hmem : (u, v) ∈ stepEdgeList prog outReg j) :
    u ∈ compiledBag prog markT j ∧ v ∈ compiledBag prog markT j := by
  have hpal0 : ∀ k : ZMod 3, Sum.inr (.pal j k) ∈ compiledBag prog markT j := by
    intro k; rw [mem_compiledBag_iff]; simp only [vertLo, vertHi]; split_ifs <;> omega
  have hpal1 : ∀ (hj : j.val < R + prog.length) (k : ZMod 3),
      Sum.inr (.pal ⟨j.val + 1, by omega⟩ k) ∈ compiledBag prog markT j := by
    intro hj k; rw [mem_compiledBag_iff]; simp only [vertLo, vertHi]; split_ifs <;> omega
  have hforce : ∀ w, w ∈ compiledBag prog markT j →
      ∀ a b, (a, b) ∈ forceP0 j w → a ∈ compiledBag prog markT j ∧ b ∈ compiledBag prog markT j := by
    intro w hw a b hab
    simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw, hpal0 1⟩
    · exact ⟨hw, hpal0 2⟩
  have hpcopy : ∀ (hj : j.val < R + prog.length) a b,
      (a, b) ∈ palCopyEdges j.val hj →
      a ∈ compiledBag prog markT j ∧ b ∈ compiledBag prog markT j := by
    intro hj a b hab
    simp only [palCopyEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨hpal1 hj _, hpal0 _⟩
  unfold stepEdgeList at hmem
  rw [List.mem_append] at hmem
  rcases hmem with htri | hrest
  · split_ifs at htri with hj0
    · simp only [initTriEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htri
      have hj0' : (⟨0, by omega⟩ : Fin (R + prog.length + 1)) = j := Fin.ext hj0.symm
      rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [hj0'] <;> exact ⟨hpal0 _, hpal0 _⟩
    · simp at htri
  · split_ifs at hrest with hj1 hj2
    · unfold initStepEdges at hrest
      rw [List.mem_append] at hrest
      rcases hrest with hpc | hf0
      · exact hpcopy (by omega) u v hpc
      · have hw : (Sum.inr (.initW ⟨j.val, hj1⟩) : E ⊕ VInt prog.length R) ∈
            compiledBag prog markT j := by
          rw [mem_compiledBag_iff]
          have hbd := wireBorn_le_wireDead prog (Sum.inl ⟨j.val, hj1⟩)
          simp only [vertLo, vertHi, wireBorn] at hbd ⊢
          exact ⟨le_rfl, hbd⟩
        exact hforce _ hw u v hf0
    · let t : Fin prog.length := ⟨j.val - R, by omega⟩
      have htj : R + t.val = j.val := by dsimp only [t]; omega
      have hge : (⟨R + t.val, by omega⟩ : Fin (R + prog.length + 1)) = j := Fin.ext htj
      have hw0 : (Sum.inr (.stepW t false) : E ⊕ VInt prog.length R) ∈ compiledBag prog markT j := by
        rw [mem_compiledBag_iff]
        have hb := wireBorn_le_wireDead prog (Sum.inr (t, false))
        simp only [vertLo, vertHi, wireBorn] at hb ⊢
        omega
      have hw1 : (Sum.inr (.stepW t true) : E ⊕ VInt prog.length R) ∈ compiledBag prog markT j := by
        rw [mem_compiledBag_iff]
        have hb := wireBorn_le_wireDead prog (Sum.inr (t, true))
        simp only [vertLo, vertHi, wireBorn] at hb ⊢
        omega
      have hh : ∀ i : Fin 6, (Sum.inr (.help t i) : E ⊕ VInt prog.length R) ∈ compiledBag prog markT j := by
        intro i; rw [mem_compiledBag_iff]; simp only [vertLo, vertHi]; omega
      have hcur : ∀ r : Fin R, (r = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r) →
          wireVert (curWireAt prog t.val (by omega) r) ∈ compiledBag prog markT j := by
        intro r hr
        have hint := curWireAt_interval prog t r hr
        cases hcw : curWireAt prog t.val (by omega) r with
        | inl r0 =>
          rw [hcw] at hint
          rw [mem_compiledBag_iff]
          simp only [wireVert, vertLo, vertHi]
          omega
        | inr tb =>
          rcases tb with ⟨t0, b0⟩
          rw [hcw] at hint
          rw [mem_compiledBag_iff]
          simp only [wireVert, vertLo, vertHi]
          omega
      have h_in_bag : ∀ e, (getI prog t).readTarget = some e →
          (Sum.inl e : E ⊕ VInt prog.length R) ∈ compiledBag prog markT j := by
        intro e he
        rw [mem_compiledBag_iff]
        simp only [vertLo, vertHi, hmark t e he]
        omega
      change (u, v) ∈ progStepEdges prog t at hrest
      unfold progStepEdges at hrest
      have hcopy_ok : ∀ a b, (a, b) ∈ palCopyEdges (E := E) (T := prog.length) (R := R) (R + t.val) (by omega) →
          a ∈ compiledBag prog markT j ∧ b ∈ compiledBag prog markT j := by
        intro a b hab
        have hEq' : palCopyEdges (E := E) (T := prog.length) (R := R) (R + t.val) (by omega) =
            palCopyEdges (E := E) (T := prog.length) (R := R) j.val hj2 := by
          simp only [palCopyEdges, htj]
        rw [hEq'] at hab
        exact hpcopy hj2 a b hab
      have hfH : ∀ i : Fin 6, ∀ a b, (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.help t i)) →
          a ∈ compiledBag prog markT j ∧ b ∈ compiledBag prog markT j := by
        intro i a b hab
        rw [hge] at hab
        exact hforce _ (hh i) a b hab
      cases hins : getI prog t with
      | rConst dst b =>
        simp only [hins, List.mem_append] at hrest
        rcases hrest with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hge] <;> exact ⟨hw0, hpal0 _⟩
        · rw [hge] at h2; exact hforce _ hw1 u v h2
        · exact hfH 0 u v h3
        · exact hfH 1 u v h4
        · exact hfH 2 u v h5
        · exact hfH 3 u v h6
        · exact hfH 4 u v h7
        · exact hfH 5 u v h8
      | rNot r =>
        have hold := hcur r (Or.inl (by simp [hins, RegInstr.slot0]))
        simp only [hins, List.mem_append] at hrest
        rcases hrest with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hge]; exact ⟨hw0, hpal0 2⟩
          · exact ⟨hw0, hold⟩
        · rw [hge] at h2; exact hforce _ hw1 u v h2
        · exact hfH 0 u v h3
        · exact hfH 1 u v h4
        · exact hfH 2 u v h5
        · exact hfH 3 u v h6
        · exact hfH 4 u v h7
        · exact hfH 5 u v h8
      | rCopy src dst hne =>
        have hold := hcur src (Or.inl (by simp [hins, RegInstr.slot0]))
        simp only [hins, List.mem_append] at hrest
        rcases hrest with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hge]; exact ⟨hh 0, hpal0 2⟩
          · exact ⟨hh 0, hold⟩
          · rw [hge]; exact ⟨hw0, hpal0 2⟩
          · exact ⟨hw0, hh 0⟩
          · rw [hge]; exact ⟨hw1, hpal0 2⟩
          · exact ⟨hw1, hh 0⟩
        · exact hfH 1 u v h2
        · exact hfH 2 u v h3
        · exact hfH 3 u v h4
        · exact hfH 4 u v h5
        · exact hfH 5 u v h6
      | rAnd r1 r2 hne =>
        have ho1 := hcur r1 (Or.inl (by simp [hins, RegInstr.slot0]))
        have ho2 := hcur r2 (Or.inr (by simp [hins, RegInstr.slot1]))
        simp only [hins, List.mem_append] at hrest
        rcases hrest with ((h0 | h1) | h2) | h3
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hge]; exact ⟨hh 0, hpal0 2⟩
          · exact ⟨hh 0, ho2⟩
          · rw [hge]; exact ⟨hw1, hpal0 2⟩
          · exact ⟨hw1, hh 0⟩
          · rw [hge]; exact ⟨hw0, hpal0 2⟩
          · rw [hge]; exact ⟨hh 1, hpal0 0⟩
          · exact ⟨hh 1, ho1⟩
          · exact ⟨hh 1, hw0⟩
          · exact ⟨hh 2, ho2⟩
          · exact ⟨hh 2, hw0⟩
          · rw [hge]; exact ⟨hh 3, hpal0 1⟩
          · exact ⟨hh 3, ho1⟩
          · exact ⟨hh 1, hh 2⟩
          · exact ⟨hh 1, hh 3⟩
        · exact hfH 4 u v h2
        · exact hfH 5 u v h3
      | rReadIn e d1 d2 hne =>
        have hx := h_in_bag e (by simp [hins, RegInstr.readTarget])
        simp only [hins, List.mem_append] at hrest
        rcases hrest with (h0 | h1) | h2
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hge]; exact ⟨hw0, hpal0 2⟩
          · rw [hge]; exact ⟨hw1, hpal0 2⟩
          · rw [hge]; exact ⟨hh 0, hpal0 1⟩
          · exact ⟨hh 0, hx⟩
          · rw [hge]; exact ⟨hh 1, hpal0 2⟩
          · exact ⟨hh 1, hx⟩
          · exact ⟨hh 1, hw0⟩
          · exact ⟨hh 0, hh 1⟩
          · rw [hge]; exact ⟨hh 2, hpal0 0⟩
          · exact ⟨hh 2, hw1⟩
          · rw [hge]; exact ⟨hh 3, hpal0 0⟩
          · exact ⟨hh 3, hx⟩
          · rw [hge]; exact ⟨hh 4, hpal0 1⟩
          · exact ⟨hh 4, hx⟩
          · exact ⟨hh 4, hw1⟩
          · exact ⟨hh 2, hh 3⟩
          · exact ⟨hh 2, hh 4⟩
        · exact hfH 5 u v h2
      | rFreeTrit idx d1 d2 hne =>
        simp only [hins, List.mem_append] at hrest
        rcases hrest with h0 | h1
        · exact hcopy_ok u v h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hge]; exact ⟨hw0, hpal0 2⟩
          · rw [hge]; exact ⟨hw1, hpal0 2⟩
          · rw [hge]; exact ⟨hh 0, hpal0 1⟩
          · exact ⟨hh 0, hh 5⟩
          · rw [hge]; exact ⟨hh 1, hpal0 2⟩
          · exact ⟨hh 1, hh 5⟩
          · exact ⟨hh 1, hw0⟩
          · exact ⟨hh 0, hh 1⟩
          · rw [hge]; exact ⟨hh 2, hpal0 0⟩
          · exact ⟨hh 2, hw1⟩
          · rw [hge]; exact ⟨hh 3, hpal0 0⟩
          · exact ⟨hh 3, hh 5⟩
          · rw [hge]; exact ⟨hh 4, hpal0 1⟩
          · exact ⟨hh 4, hh 5⟩
          · exact ⟨hh 4, hw1⟩
          · exact ⟨hh 2, hh 3⟩
          · exact ⟨hh 2, hh 4⟩
    · have hj_last : j.val = R + prog.length := by have := j.isLt; omega
      have hjeq : (⟨R + prog.length, by omega⟩ : Fin (R + prog.length + 1)) = j := Fin.ext hj_last.symm
      have hbr : (Sum.inr .branch : E ⊕ VInt prog.length R) ∈ compiledBag prog markT j := by
        rw [mem_compiledBag_iff]; simp only [vertLo, vertHi]; omega
      have hok : wireVert (curWireAt prog prog.length le_rfl outReg) ∈ compiledBag prog markT j := by
        have hd := wireDead_of_final prog outReg
        have hb := wireBorn_curWireAt_lt prog prog.length le_rfl outReg
        cases hcw : curWireAt prog prog.length le_rfl outReg with
        | inl r0 =>
          rw [hcw] at hd hb
          rw [mem_compiledBag_iff]; simp only [wireVert, vertLo, vertHi]; omega
        | inr tb =>
          rcases tb with ⟨t0, b0⟩
          rw [hcw] at hd hb
          rw [mem_compiledBag_iff]; simp only [wireVert, vertLo, vertHi]; omega
      simp only [branchEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hbr, hok⟩
      · rw [hjeq]; exact ⟨hbr, hpal0 1⟩

lemma compiledGraph_adj_in_bag {E : Type} [Fintype E] {R s : ℕ} (prog : List (RegInstr E R s))
    (outReg : Fin R) (markT : E → Fin prog.length)
    (hmark : ∀ (t : Fin prog.length) (e : E), (getI prog t).readTarget = some e → markT e = t)
    (u v : E ⊕ VInt prog.length R) (hadj : (compiledGraph prog outReg).Adj u v) :
    ∃ j : Fin (R + prog.length + 1),
      u ∈ compiledBag prog markT j ∧ v ∈ compiledBag prog markT j := by
  rcases hadj.2 with ⟨j, hj | hj⟩
  · exact ⟨j, stepEdgeList_in_bag prog outReg markT hmark j u v hj⟩
  · exact ⟨j, (stepEdgeList_in_bag prog outReg markT hmark j v u hj).symm⟩

lemma compiledGraph_deg_le {E : Type} [Fintype E] [DecidableEq E] {R s : ℕ}
    (prog : List (RegInstr E R s)) (outReg : Fin R) (markT : E → Fin prog.length)
    (hmark : ∀ (t : Fin prog.length) (e : E), (getI prog t).readTarget = some e → markT e = t)
    [DecidableRel (compiledGraph prog outReg).Adj]
    (v : E ⊕ VInt prog.length R) :
    (Finset.univ.filter (fun u => (compiledGraph prog outReg).Adj v u)).card ≤ 180 := by
  have hsteps : ∃ (J : Finset (Fin (R + prog.length + 1))), J.card ≤ 3 ∧
      ∀ (j : Fin (R + prog.length + 1)) (u : E ⊕ VInt prog.length R),
        ((v, u) ∈ stepEdgeList prog outReg j ∨ (u, v) ∈ stepEdgeList prog outReg j) → j ∈ J := by
    have hin : ∀ j u, ((v, u) ∈ stepEdgeList prog outReg j ∨ (u, v) ∈ stepEdgeList prog outReg j) →
        v ∈ compiledBag prog markT j := by
      intro j u h
      rcases h with h | h
      · exact (stepEdgeList_in_bag prog outReg markT hmark j v u h).1
      · exact (stepEdgeList_in_bag prog outReg markT hmark j u v h).2
    have hwire_steps : ∀ (w : WireId prog.length R),
        (∀ j u, ((wireVert (E := E) w, u) ∈ stepEdgeList prog outReg j ∨
          (u, wireVert (E := E) w) ∈ stepEdgeList prog outReg j) →
          j.val = wireBorn w ∨ j.val = wireDead prog w) := by
      intro w j u hmem
      have hmem' : (wireVert (E := E) w, u) ∈ stepEdgeList prog outReg j ∨
          (u, wireVert (E := E) w) ∈ stepEdgeList prog outReg j := hmem
      unfold stepEdgeList at hmem'
      have hnot_tri : ∀ a b, (a, b) ∈ initTriEdges (E := E) (T := prog.length) (R := R) →
          a ≠ wireVert w ∧ b ≠ wireVert w := by
        intro a b hab
        simp only [initTriEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          cases w <;> simp [wireVert]
      have hnot_pcopy : ∀ (t : ℕ) (ht : t < R + prog.length) a b,
          (a, b) ∈ palCopyEdges (E := E) (T := prog.length) (R := R) t ht →
          a ≠ wireVert w ∧ b ≠ wireVert w := by
        intro t ht a b hab
        simp only [palCopyEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          cases w <;> simp [wireVert]
      have hnot_fH : ∀ (g : Fin (R + prog.length + 1)) (t : Fin prog.length) (i : Fin 6) a b,
          (a, b) ∈ forceP0 (E := E) g (Sum.inr (.help t i)) →
          a ≠ wireVert w ∧ b ≠ wireVert w := by
        intro g t i a b hab
        simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [wireVert]
      have hrest : (wireVert (E := E) w, u) ∈
          (if hj1 : j.val < R then initStepEdges ⟨j.val, hj1⟩
           else if hj2 : j.val < R + prog.length then progStepEdges prog ⟨j.val - R, by omega⟩
           else branchEdges prog outReg) ∨
          (u, wireVert (E := E) w) ∈
          (if hj1 : j.val < R then initStepEdges ⟨j.val, hj1⟩
           else if hj2 : j.val < R + prog.length then progStepEdges prog ⟨j.val - R, by omega⟩
           else branchEdges prog outReg) := by
        rcases hmem' with hm | hm
        · rw [List.mem_append] at hm
          rcases hm with ht | hr
          · split_ifs at ht
            · exact absurd rfl (hnot_tri _ _ ht).1
            · simp at ht
          · exact Or.inl hr
        · rw [List.mem_append] at hm
          rcases hm with ht | hr
          · split_ifs at ht
            · exact absurd rfl (hnot_tri _ _ ht).2
            · simp at ht
          · exact Or.inr hr
      split_ifs at hrest with hj1 hj2
      · left
        have hEq : w = Sum.inl ⟨j.val, hj1⟩ := by
          unfold initStepEdges at hrest
          rcases hrest with hm | hm <;> rw [List.mem_append] at hm
          · rcases hm with hp | hf
            · exact absurd rfl (hnot_pcopy _ _ _ _ hp).1
            · simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hf
              rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases w <;> simp [wireVert] at h1 <;> simp [h1]
          · rcases hm with hp | hf
            · exact absurd rfl (hnot_pcopy _ _ _ _ hp).2
            · simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hf
              rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases w <;> simp [wireVert] at h2
        rw [hEq]; rfl
      · let t : Fin prog.length := ⟨j.val - R, by omega⟩
        have htj : R + t.val = j.val := by dsimp only [t]; omega
        have hwire_in_pair : ∀ a b, (a = wireVert w ∨ b = wireVert w) →
            (a, b) ∈ progStepEdges prog t →
            j.val = wireBorn w ∨ j.val = wireDead prog w := by
          intro a b hab hpe
          have hstepW : ∀ slot : Bool, wireVert (E := E) w = Sum.inr (.stepW t slot) →
              j.val = wireBorn w := by
            intro slot hw
            cases w with
            | inl _ => simp [wireVert] at hw
            | inr tb =>
              rcases tb with ⟨t', b'⟩
              simp only [wireVert, Sum.inr.injEq, VInt.stepW.injEq] at hw
              rcases hw with ⟨rfl, rfl⟩
              simp [wireBorn, htj]
          have hcurW : ∀ r : Fin R, (r = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r) →
              wireVert (E := E) w = wireVert (curWireAt prog t.val (by omega) r) →
              j.val = wireDead prog w := by
            intro r hr hw
            have hEq : w = curWireAt prog t.val (by omega) r := by
              cases w with
              | inl r1 =>
                cases hcw : curWireAt prog t.val (by omega) r with
                | inl r2 => rw [hcw] at hw; simp [wireVert] at hw; rw [hw]
                | inr _ => rw [hcw] at hw; simp [wireVert] at hw
              | inr p1 =>
                cases hcw : curWireAt prog t.val (by omega) r with
                | inl _ => rw [hcw] at hw; simp [wireVert] at hw
                | inr p2 =>
                  rw [hcw] at hw; simp only [wireVert, Sum.inr.injEq, VInt.stepW.injEq] at hw
                  exact congrArg Sum.inr (Prod.ext hw.1 hw.2)
            rw [hEq, wireDead_of_overwrite prog t r hr, htj]
          have hnot_other : ∀ x : E ⊕ VInt prog.length R,
              (∃ k, x = Sum.inr (.pal ⟨R + t.val, by omega⟩ k)) ∨
              (∃ i, x = Sum.inr (.help t i)) ∨
              (∃ e, x = Sum.inl e) → x ≠ wireVert w := by
            intro x hx hxw
            rcases hx with ⟨k, rfl⟩ | ⟨i, rfl⟩ | ⟨e, rfl⟩ <;> cases w <;> simp [wireVert] at hxw
          have hpair_elim : ∀ p1 p2 : E ⊕ VInt prog.length R, a = p1 → b = p2 →
              ((p1 = wireVert w → j.val = wireBorn w ∨ j.val = wireDead prog w) ∧
               (p2 = wireVert w → j.val = wireBorn w ∨ j.val = wireDead prog w)) →
              j.val = wireBorn w ∨ j.val = wireDead prog w := by
            intro p1 p2 ha hb hp
            subst ha; subst hb
            rcases hab with h1 | h2
            · exact hp.1 h1
            · exact hp.2 h2
          unfold progStepEdges at hpe
          have hfH' : ∀ i : Fin 6, (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.help t i)) →
              False := by
            intro i hfi
            rcases hab with rfl | rfl
            · exact (hnot_fH _ _ _ _ _ hfi).1 rfl
            · exact (hnot_fH _ _ _ _ _ hfi).2 rfl
          have hpc' : (a, b) ∈ palCopyEdges (R + t.val) (by omega) → False := by
            intro hpi
            rcases hab with rfl | rfl
            · exact (hnot_pcopy _ _ _ _ hpi).1 rfl
            · exact (hnot_pcopy _ _ _ _ hpi).2 rfl
          have hfw1 : (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.stepW t true)) →
              j.val = wireBorn w ∨ j.val = wireDead prog w := by
            intro hfi
            simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hfi
            rcases hfi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
          cases hins : getI prog t with
          | rConst dst b0 =>
            simp only [hins, List.mem_append] at hpe
            rcases hpe with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
            · exact hfw1 h2
            · exact (hfH' 0 h3).elim
            · exact (hfH' 1 h4).elim
            · exact (hfH' 2 h5).elim
            · exact (hfH' 3 h6).elim
            · exact (hfH' 4 h7).elim
            · exact (hfH' 5 h8).elim
          | rNot r =>
            have hr : r = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r :=
              Or.inl (by simp [hins, RegInstr.slot0])
            simp only [hins, List.mem_append] at hpe
            rcases hpe with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => Or.inr (hcurW r hr h.symm)⟩
            · exact hfw1 h2
            · exact (hfH' 0 h3).elim
            · exact (hfH' 1 h4).elim
            · exact (hfH' 2 h5).elim
            · exact (hfH' 3 h6).elim
            · exact (hfH' 4 h7).elim
            · exact (hfH' 5 h8).elim
          | rCopy src dst hne =>
            have hr : src = (getI prog t).slot0 ∨ (getI prog t).slot1 = some src :=
              Or.inl (by simp [hins, RegInstr.slot0])
            simp only [hins, List.mem_append] at hpe
            rcases hpe with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inr (hcurW src hr h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
            · exact (hfH' 1 h2).elim
            · exact (hfH' 2 h3).elim
            · exact (hfH' 3 h4).elim
            · exact (hfH' 4 h5).elim
            · exact (hfH' 5 h6).elim
          | rAnd r1 r2 hne =>
            have hr1 : r1 = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r1 :=
              Or.inl (by simp [hins, RegInstr.slot0])
            have hr2 : r2 = (getI prog t).slot0 ∨ (getI prog t).slot1 = some r2 :=
              Or.inr (by simp [hins, RegInstr.slot1])
            simp only [hins, List.mem_append] at hpe
            rcases hpe with ((h0 | h1) | h2) | h3
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inr (hcurW r2 hr2 h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inr (hcurW r1 hr1 h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW false h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inr (hcurW r2 hr2 h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW false h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inr (hcurW r1 hr1 h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
            · exact (hfH' 4 h2).elim
            · exact (hfH' 5 h3).elim
          | rReadIn e d1 d2 hne =>
            simp only [hins, List.mem_append] at hpe
            rcases hpe with (h0 | h1) | h2
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inr ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inr ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW false h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW true h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inr ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inr ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW true h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
            · exact (hfH' 5 h2).elim
          | rFreeTrit idx d1 d2 hne =>
            simp only [hins, List.mem_append] at hpe
            rcases hpe with h0 | h1
            · exact (hpc' h0).elim
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW false h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => Or.inl (hstepW true h.symm),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW false h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW true h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inl ⟨_, rfl⟩))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => Or.inl (hstepW true h.symm)⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
              · exact hpair_elim _ _ rfl rfl ⟨fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩))),
                  fun h => absurd h (hnot_other _ (Or.inr (Or.inl ⟨_, rfl⟩)))⟩
        rcases hrest with hm | hm
        · exact hwire_in_pair _ _ (Or.inl rfl) hm
        · exact hwire_in_pair _ _ (Or.inr rfl) hm
      · right
        have hj_last : j.val = R + prog.length := by have := j.isLt; omega
        have hEq : w = curWireAt prog prog.length le_rfl outReg := by
          simp only [branchEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrest
          rcases hrest with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
          · cases w <;> simp [wireVert] at h1
          · cases w <;> simp [wireVert] at h1
          · cases w with
            | inl r1 =>
              cases hcw : curWireAt prog prog.length le_rfl outReg with
              | inl r2 => rw [hcw] at h2; simp [wireVert] at h2; rw [h2]
              | inr _ => rw [hcw] at h2; simp [wireVert] at h2
            | inr p1 =>
              cases hcw : curWireAt prog prog.length le_rfl outReg with
              | inl _ => rw [hcw] at h2; simp [wireVert] at h2
              | inr p2 =>
                rw [hcw] at h2; simp only [wireVert, Sum.inr.injEq, VInt.stepW.injEq] at h2
                exact congrArg Sum.inr (Prod.ext h2.1 h2.2)
          · cases w <;> simp [wireVert] at h2
        rw [hEq, wireDead_of_final prog outReg, hj_last]
    rcases v with e | v
    · refine ⟨{⟨R + (markT e).val, by have := (markT e).isLt; omega⟩}, by simp, fun j u h => ?_⟩
      have hb := hin j u h
      rw [compiledBag_inl_iff] at hb
      simp [hb]
    · cases v with
      | pal t k =>
        let J : Finset (Fin (R + prog.length + 1)) :=
          {t, ⟨if t.val = 0 then 0 else t.val - 1, by have := t.isLt; split_ifs <;> omega⟩}
        refine ⟨J, Finset.card_le_two.trans (by omega), fun j u h => ?_⟩
        have hb := hin j u h
        rw [mem_compiledBag_iff] at hb
        simp only [vertLo, vertHi] at hb
        simp only [J, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        split_ifs at hb ⊢ <;> omega
      | initW r =>
        let w : WireId prog.length R := Sum.inl r
        have hbd := wireBorn_le_wireDead prog w
        have hdl := wireDead_le prog w
        let J : Finset (Fin (R + prog.length + 1)) :=
          {⟨wireBorn w, by omega⟩, ⟨wireDead prog w, by omega⟩}
        refine ⟨J, Finset.card_le_two.trans (by omega), fun j u h => ?_⟩
        have hws := hwire_steps w j u h
        simp only [J, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hws
      | stepW t b =>
        let w : WireId prog.length R := Sum.inr (t, b)
        have hbd := wireBorn_le_wireDead prog w
        have hdl := wireDead_le prog w
        let J : Finset (Fin (R + prog.length + 1)) :=
          {⟨wireBorn w, by omega⟩, ⟨wireDead prog w, by omega⟩}
        refine ⟨J, Finset.card_le_two.trans (by omega), fun j u h => ?_⟩
        have hws := hwire_steps w j u h
        simp only [J, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hws
      | help t i =>
        refine ⟨{⟨R + t.val, by have := t.isLt; omega⟩}, by simp, fun j u h => ?_⟩
        have hb := hin j u h
        rw [mem_compiledBag_iff] at hb
        simp only [vertLo, vertHi] at hb
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      | branch =>
        refine ⟨{⟨R + prog.length, by omega⟩}, by simp, fun j u h => ?_⟩
        have hb := hin j u h
        rw [mem_compiledBag_iff] at hb
        simp only [vertLo, vertHi] at hb
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
  rcases hsteps with ⟨J, hJcard, hJmem⟩
  let N : Finset (E ⊕ VInt prog.length R) :=
    J.biUnion (fun j => ((stepEdgeList prog outReg j).map Prod.fst).toFinset ∪
      ((stepEdgeList prog outReg j).map Prod.snd).toFinset)
  have hsub : Finset.univ.filter (fun u => (compiledGraph prog outReg).Adj v u) ⊆ N := by
    intro u hu
    have hadj := (Finset.mem_filter.mp hu).2
    rcases hadj.2 with ⟨j, hj | hj⟩
    · refine Finset.mem_biUnion.mpr ⟨j, hJmem j u (Or.inl hj), Finset.mem_union_right _ ?_⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, u), hj, rfl⟩)
    · refine Finset.mem_biUnion.mpr ⟨j, hJmem j u (Or.inr hj), Finset.mem_union_left _ ?_⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, v), hj, rfl⟩)
  calc
    (Finset.univ.filter (fun u => (compiledGraph prog outReg).Adj v u)).card
      ≤ N.card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ J, (((stepEdgeList prog outReg j).map Prod.fst).toFinset ∪
        ((stepEdgeList prog outReg j).map Prod.snd).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, 60 := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (((stepEdgeList prog outReg j).map Prod.fst).toFinset).card ≤ 30 :=
        le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact stepEdgeList_length_le prog outReg j)
      have h2 : (((stepEdgeList prog outReg j).map Prod.snd).toFinset).card ≤ 30 :=
        le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact stepEdgeList_length_le prog outReg j)
      omega
    _ = J.card * 60 := by simp
    _ ≤ 180 := by omega

lemma gadget_forceP0_uniq (c : ZMod 3) (h1 : c ≠ 1) (h2 : c ≠ 2) : c = 0 := by
  revert c h1 h2; decide

lemma gadget_palCopy_uniq (q0 q1 q2 : ZMod 3)
    (h01 : q0 ≠ 1) (h02 : q0 ≠ 2) (h10 : q1 ≠ 0) (h12 : q1 ≠ 2)
    (h20 : q2 ≠ 0) (h21 : q2 ≠ 1) : q0 = 0 ∧ q1 = 1 ∧ q2 = 2 := by
  revert q0 q1 q2 h01 h02 h10 h12 h20 h21; decide

lemma gadget_const_uniq (b : Bool) (w0 : ZMod 3)
    (h1 : w0 ≠ 2) (h2 : w0 ≠ (if b then 0 else 1)) : w0 = boolCol b := by
  revert b w0 h1 h2; decide

lemma gadget_not_uniq (b : Bool) (w0 : ZMod 3)
    (h1 : w0 ≠ 2) (h2 : w0 ≠ boolCol b) : w0 = boolCol (!b) := by
  revert b w0 h1 h2; decide

lemma gadget_copy_uniq (b : Bool) (w0 w1 h0 : ZMod 3)
    (e1 : h0 ≠ 2) (e2 : h0 ≠ boolCol b) (e3 : w0 ≠ 2) (e4 : w0 ≠ h0)
    (e5 : w1 ≠ 2) (e6 : w1 ≠ h0) :
    w0 = boolCol b ∧ w1 = boolCol b ∧ h0 = boolCol (!b) := by
  revert b w0 w1 h0 e1 e2 e3 e4 e5 e6; decide

def andH0 (b2 : Bool) : ZMod 3 := if b2 then 0 else 1
def andH1 (b1 : Bool) : ZMod 3 := if b1 then 2 else 1
def andH2 (b1 b2 : Bool) : ZMod 3 := if b1 then (if b2 then 0 else 1) else 2
def andH3 (b1 : Bool) : ZMod 3 := if b1 then 0 else 2

lemma gadget_and_copy_part (b2 : Bool) (w1 h0 : ZMod 3)
    (e1 : h0 ≠ 2) (e2 : h0 ≠ boolCol b2) (e3 : w1 ≠ 2) (e4 : w1 ≠ h0) :
    w1 = boolCol b2 ∧ h0 = andH0 b2 := by
  revert b2 w1 h0 e1 e2 e3 e4; decide

lemma gadget_and_core (b1 b2 : Bool) (w0 h1 h2 h3 : ZMod 3)
    (e5 : w0 ≠ 2) (e6 : h1 ≠ 0) (e7 : h1 ≠ boolCol b1) (e8 : h1 ≠ w0)
    (e9 : h2 ≠ boolCol b2) (e10 : h2 ≠ w0) (e11 : h3 ≠ 1) (e12 : h3 ≠ boolCol b1)
    (e13 : h1 ≠ h2) (e14 : h1 ≠ h3) :
    w0 = boolCol (b1 && b2) ∧ h1 = andH1 b1 ∧ h2 = andH2 b1 b2 ∧ h3 = andH3 b1 := by
  cases b1 <;> cases b2 <;> fin_cases w0 <;> fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;>
    first
    | exact absurd rfl e5 | exact absurd rfl e6 | exact absurd rfl e7 | exact absurd rfl e8
    | exact absurd rfl e9 | exact absurd rfl e10 | exact absurd rfl e11 | exact absurd rfl e12
    | exact absurd rfl e13 | exact absurd rfl e14 | exact ⟨rfl, rfl, rfl, rfl⟩

lemma gadget_and_uniq (b1 b2 : Bool) (w0 w1 h0 h1 h2 h3 : ZMod 3)
    (e1 : h0 ≠ 2) (e2 : h0 ≠ boolCol b2) (e3 : w1 ≠ 2) (e4 : w1 ≠ h0)
    (e5 : w0 ≠ 2) (e6 : h1 ≠ 0) (e7 : h1 ≠ boolCol b1) (e8 : h1 ≠ w0)
    (e9 : h2 ≠ boolCol b2) (e10 : h2 ≠ w0) (e11 : h3 ≠ 1) (e12 : h3 ≠ boolCol b1)
    (e13 : h1 ≠ h2) (e14 : h1 ≠ h3) :
    w0 = boolCol (b1 && b2) ∧ w1 = boolCol b2 ∧
    h0 = andH0 b2 ∧ h1 = andH1 b1 ∧ h2 = andH2 b1 b2 ∧ h3 = andH3 b1 := by
  have hc := gadget_and_copy_part b2 w1 h0 e1 e2 e3 e4
  have ha := gadget_and_core b1 b2 w0 h1 h2 h3 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  exact ⟨ha.1, hc.1, hc.2, ha.2.1, ha.2.2.1, ha.2.2.2⟩

lemma gadget_and_valid (b1 b2 : Bool) :
    andH0 b2 ≠ 2 ∧ andH0 b2 ≠ boolCol b2 ∧ boolCol b2 ≠ 2 ∧ boolCol b2 ≠ andH0 b2 ∧
    boolCol (b1 && b2) ≠ 2 ∧ andH1 b1 ≠ 0 ∧ andH1 b1 ≠ boolCol b1 ∧
    andH1 b1 ≠ boolCol (b1 && b2) ∧ andH2 b1 b2 ≠ boolCol b2 ∧
    andH2 b1 b2 ≠ boolCol (b1 && b2) ∧ andH3 b1 ≠ 1 ∧ andH3 b1 ≠ boolCol b1 ∧
    andH1 b1 ≠ andH2 b1 b2 ∧ andH1 b1 ≠ andH3 b1 := by
  revert b1 b2; decide

def decH0 (x : ZMod 3) : ZMod 3 := if x = 2 then 0 else 2
def decH1 (x : ZMod 3) : ZMod 3 := if x = 1 then 0 else 1
def decH2 (x : ZMod 3) : ZMod 3 := if x = 2 then 2 else 1
def decH3 (x : ZMod 3) : ZMod 3 := if x = 2 then 1 else 2
def decH4 (x : ZMod 3) : ZMod 3 := if x = 2 then 0 else 2

lemma gadget_dec_part1 (x w0 h0 h1 : ZMod 3)
    (e1 : w0 ≠ 2) (e3 : h0 ≠ 1) (e4 : h0 ≠ x) (e5 : h1 ≠ 2)
    (e6 : h1 ≠ x) (e7 : h1 ≠ w0) (e8 : h0 ≠ h1) :
    w0 = boolCol (decide (x = 1)) ∧ h0 = decH0 x ∧ h1 = decH1 x := by
  revert x w0 h0 h1 e1 e3 e4 e5 e6 e7 e8; decide

lemma gadget_dec_part2 (x w1 h2 h3 h4 : ZMod 3)
    (e2 : w1 ≠ 2) (e9 : h2 ≠ 0) (e10 : h2 ≠ w1) (e11 : h3 ≠ 0) (e12 : h3 ≠ x)
    (e13 : h4 ≠ 1) (e14 : h4 ≠ x) (e15 : h4 ≠ w1) (e16 : h2 ≠ h3) (e17 : h2 ≠ h4) :
    w1 = boolCol (decide (x = 2)) ∧ h2 = decH2 x ∧ h3 = decH3 x ∧ h4 = decH4 x := by
  fin_cases x <;> fin_cases w1 <;> fin_cases h2 <;> fin_cases h3 <;> fin_cases h4 <;>
    first
    | exact absurd rfl e2 | exact absurd rfl e9 | exact absurd rfl e10 | exact absurd rfl e11
    | exact absurd rfl e12 | exact absurd rfl e13 | exact absurd rfl e14 | exact absurd rfl e15
    | exact absurd rfl e16 | exact absurd rfl e17 | exact ⟨rfl, rfl, rfl, rfl⟩

lemma gadget_dec_uniq (x w0 w1 h0 h1 h2 h3 h4 : ZMod 3)
    (e1 : w0 ≠ 2) (e2 : w1 ≠ 2)
    (e3 : h0 ≠ 1) (e4 : h0 ≠ x) (e5 : h1 ≠ 2) (e6 : h1 ≠ x) (e7 : h1 ≠ w0) (e8 : h0 ≠ h1)
    (e9 : h2 ≠ 0) (e10 : h2 ≠ w1) (e11 : h3 ≠ 0) (e12 : h3 ≠ x)
    (e13 : h4 ≠ 1) (e14 : h4 ≠ x) (e15 : h4 ≠ w1) (e16 : h2 ≠ h3) (e17 : h2 ≠ h4) :
    w0 = boolCol (decide (x = 1)) ∧ w1 = boolCol (decide (x = 2)) ∧
    h0 = decH0 x ∧ h1 = decH1 x ∧ h2 = decH2 x ∧ h3 = decH3 x ∧ h4 = decH4 x := by
  have p1 := gadget_dec_part1 x w0 h0 h1 e1 e3 e4 e5 e6 e7 e8
  have p2 := gadget_dec_part2 x w1 h2 h3 h4 e2 e9 e10 e11 e12 e13 e14 e15 e16 e17
  exact ⟨p1.1, p2.1, p1.2.1, p1.2.2, p2.2.1, p2.2.2.1, p2.2.2.2⟩

lemma gadget_dec_valid (x : ZMod 3) :
    boolCol (decide (x = 1)) ≠ 2 ∧ boolCol (decide (x = 2)) ≠ 2 ∧
    decH0 x ≠ 1 ∧ decH0 x ≠ x ∧ decH1 x ≠ 2 ∧ decH1 x ≠ x ∧
    decH1 x ≠ boolCol (decide (x = 1)) ∧ decH0 x ≠ decH1 x ∧
    decH2 x ≠ 0 ∧ decH2 x ≠ boolCol (decide (x = 2)) ∧ decH3 x ≠ 0 ∧ decH3 x ≠ x ∧
    decH4 x ≠ 1 ∧ decH4 x ≠ x ∧ decH4 x ≠ boolCol (decide (x = 2)) ∧
    decH2 x ≠ decH3 x ∧ decH2 x ≠ decH4 x := by
  revert x; decide

lemma card_branch_choices (σ : Equiv.Perm (ZMod 3)) (b : Bool) :
    (Finset.univ.filter (fun br : ZMod 3 => br ≠ σ (boolCol b) ∧ br ≠ σ 1)).card =
      if b then 2 else 1 := by
  revert σ b; decide

def stateAt {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) (k : ℕ) : Fin R → Bool :=
  execProg xRel α (prog.take k) (fun _ => false)

lemma stateAt_zero {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) :
    stateAt prog xRel α 0 = fun _ => false := rfl

lemma stateAt_succ {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) (t : Fin prog.length) :
    stateAt prog xRel α (t.val + 1) =
      execInstr xRel α (getI prog t) (stateAt prog xRel α t.val) := by
  unfold stateAt getI
  rw [List.take_succ_eq_append_getElem t.isLt, execProg_append]
  rfl

lemma stateAt_length {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) :
    stateAt prog xRel α prog.length = execProg xRel α prog (fun _ => false) := by
  simp [stateAt]

def stepWRel {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) (t : Fin prog.length) (slot : Bool) : ZMod 3 :=
  let st := stateAt prog xRel α t.val
  match getI prog t, slot with
  | .rConst _ b, false => boolCol b
  | .rConst _ _, true => 0
  | .rNot r, false => boolCol (!(st r))
  | .rNot _, true => 0
  | .rCopy src _ _, false => boolCol (st src)
  | .rCopy src _ _, true => boolCol (st src)
  | .rAnd r1 r2 _, false => boolCol (st r1 && st r2)
  | .rAnd _ r2 _, true => boolCol (st r2)
  | .rReadIn e _ _ _, false => boolCol (decide (xRel e = 1))
  | .rReadIn e _ _ _, true => boolCol (decide (xRel e = 2))
  | .rFreeTrit idx _ _ _, false => boolCol (decide (α idx = 1))
  | .rFreeTrit idx _ _ _, true => boolCol (decide (α idx = 2))

def helpRel {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (xRel : E → ZMod 3) (α : Fin s → ZMod 3) (t : Fin prog.length) (i : Fin 6) : ZMod 3 :=
  let st := stateAt prog xRel α t.val
  match getI prog t with
  | .rConst _ _ => 0
  | .rNot _ => 0
  | .rCopy src _ _ => if i = 0 then boolCol (!(st src)) else 0
  | .rAnd r1 r2 _ =>
    if i = 0 then andH0 (st r2)
    else if i = 1 then andH1 (st r1)
    else if i = 2 then andH2 (st r1) (st r2)
    else if i = 3 then andH3 (st r1)
    else 0
  | .rReadIn e _ _ _ =>
    let v := xRel e
    if i = 0 then decH0 v
    else if i = 1 then decH1 v
    else if i = 2 then decH2 v
    else if i = 3 then decH3 v
    else if i = 4 then decH4 v
    else 0
  | .rFreeTrit idx _ _ _ =>
    let v := α idx
    if i = 0 then decH0 v
    else if i = 1 then decH1 v
    else if i = 2 then decH2 v
    else if i = 3 then decH3 v
    else if i = 4 then decH4 v
    else v

def buildCol {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (x : E → ZMod 3) (σ : Equiv.Perm (ZMod 3)) (α : Fin s → ZMod 3) (br : ZMod 3) :
    VInt prog.length R → ZMod 3
  | .pal _ k => σ k
  | .initW _ => σ 0
  | .stepW t slot => σ (stepWRel prog (fun e => σ.symm (x e)) α t slot)
  | .help t i => σ (helpRel prog (fun e => σ.symm (x e)) α t i)
  | .branch => br

lemma buildCol_curWire {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (x : E → ZMod 3) (σ : Equiv.Perm (ZMod 3)) (α : Fin s → ZMod 3) (br : ZMod 3) :
    ∀ (k : ℕ) (hk : k ≤ prog.length) (r : Fin R),
      Sum.elim x (buildCol prog x σ α br) (wireVert (curWireAt prog k hk r)) =
        σ (boolCol (stateAt prog (fun e => σ.symm (x e)) α k r)) := by
  intro k
  induction k with
  | zero =>
    intro _ r
    simp [curWireAt, wireVert, buildCol, stateAt_zero, boolCol]
  | succ k ih =>
    intro hk r
    let t : Fin prog.length := ⟨k, by omega⟩
    have hst := stateAt_succ prog (fun e => σ.symm (x e)) α t
    dsimp only [t] at hst
    rw [hst]
    change Sum.elim x (buildCol prog x σ α br)
      (wireVert (if r = (getI prog t).slot0 then Sum.inr (t, false)
                 else if (getI prog t).slot1 = some r then Sum.inr (t, true)
                 else curWireAt prog k (by omega) r)) = _
    cases hins : getI prog t with
    | rConst dst b =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr : r = dst
      · subst hr; simp [wireVert, buildCol, stepWRel, hins]
      · simp [hr, ih (by omega) r]
    | rNot r0 =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr : r = r0
      · subst hr; simp [wireVert, buildCol, stepWRel, hins, t]
      · simp [hr, ih (by omega) r]
    | rCopy src dst hne =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr1 : r = src
      · subst hr1; simp [hne, wireVert, buildCol, stepWRel, hins, t]
      · by_cases hr2 : r = dst
        · subst hr2; simp [hr1, wireVert, buildCol, stepWRel, hins, t]
        · have hne2 : some dst ≠ some r := fun h => hr2 (Option.some.inj h).symm
          simp [hr1, hr2, hne2, ih (by omega) r]
    | rAnd r1 r2 hne =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr1 : r = r1
      · subst hr1; simp [wireVert, buildCol, stepWRel, hins, t]
      · by_cases hr2 : r = r2
        · subst hr2; simp [hr1, wireVert, buildCol, stepWRel, hins, t]
        · have hne2 : some r2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
          simp [hr1, hne2, ih (by omega) r]
    | rReadIn e d1 d2 hne =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr1 : r = d1
      · subst hr1; simp [wireVert, buildCol, stepWRel, hins]
      · by_cases hr2 : r = d2
        · subst hr2; simp [hr1, wireVert, buildCol, stepWRel, hins]
        · have hne2 : some d2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
          simp [hr1, hr2, hne2, ih (by omega) r]
    | rFreeTrit idx d1 d2 hne =>
      simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
      by_cases hr1 : r = d1
      · subst hr1; simp [wireVert, buildCol, stepWRel, hins]
      · by_cases hr2 : r = d2
        · subst hr2; simp [hr1, wireVert, buildCol, stepWRel, hins]
        · have hne2 : some d2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
          simp [hr1, hr2, hne2, ih (by omega) r]

lemma buildCol_proper {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R)
    (x : E → ZMod 3) (σ : Equiv.Perm (ZMod 3)) (α : Fin s → ZMod 3) (br : ZMod 3)
    (hbr1 : br ≠ σ (boolCol (execProg (fun e => σ.symm (x e)) α prog (fun _ => false) outReg)))
    (hbr2 : br ≠ σ 1) :
    ∀ u v, (compiledGraph prog outReg).Adj u v →
      Sum.elim x (buildCol prog x σ α br) u ≠ Sum.elim x (buildCol prog x σ α br) v := by
  let c := Sum.elim x (buildCol prog x σ α br)
  let xRel : E → ZMod 3 := fun e => σ.symm (x e)
  have hxRel : ∀ e, c (Sum.inl e) = σ (xRel e) := fun e => (σ.apply_symm_apply (x e)).symm
  have hcur : ∀ (k : ℕ) (hk : k ≤ prog.length) (r : Fin R),
      c (wireVert (curWireAt prog k hk r)) = σ (boolCol (stateAt prog xRel α k r)) :=
    buildCol_curWire prog x σ α br
  have hedge : ∀ (j : Fin (R + prog.length + 1)) (u v : E ⊕ VInt prog.length R),
      (u, v) ∈ stepEdgeList prog outReg j → c u ≠ c v := by
    intro j u v hmem
    have hpcopy : ∀ (t : ℕ) (ht : t < R + prog.length) a b,
        (a, b) ∈ palCopyEdges (E := E) (T := prog.length) (R := R) t ht → c a ≠ c b := by
      intro t ht a b hab
      simp only [palCopyEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact fun h => by have := σ.injective h; revert this; decide
    have hforce0 : ∀ (g : Fin (R + prog.length + 1)) w, c w = σ 0 →
        ∀ a b, (a, b) ∈ forceP0 g w → c a ≠ c b := by
      intro g w hw a b hab
      simp only [forceP0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [hw]; exact fun h => by have := σ.injective h; revert this; decide)
    unfold stepEdgeList at hmem
    rw [List.mem_append] at hmem
    rcases hmem with htri | hrest
    · split_ifs at htri
      · simp only [initTriEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htri
        rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact fun h => by have := σ.injective h; revert this; decide
      · simp at htri
    · split_ifs at hrest with hj1 hj2
      · unfold initStepEdges at hrest
        rw [List.mem_append] at hrest
        rcases hrest with hpc | hf0
        · exact hpcopy _ _ u v hpc
        · exact hforce0 _ _ rfl u v hf0
      · let t : Fin prog.length := ⟨j.val - R, by omega⟩
        change (u, v) ∈ progStepEdges prog t at hrest
        unfold progStepEdges at hrest
        have hfH : ∀ i : Fin 6, helpRel prog xRel α t i = 0 →
            ∀ a b, (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.help t i)) → c a ≠ c b := by
          intro i hi a b hab
          exact hforce0 _ _ (by simp [c, buildCol, xRel, hi]) a b hab
        cases hins : getI prog t with
        | rConst dst b =>
          simp only [hins, List.mem_append] at hrest
          rcases hrest with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [c, Sum.elim_inr, buildCol, stepWRel, hins]; intro h;
               have := σ.injective h; cases b <;> (simp only [boolCol, ite_true] at this; revert this; decide))
          · exact hforce0 _ _ (by simp [c, buildCol, stepWRel, hins]) u v h2
          · exact hfH 0 (by simp [helpRel, hins]) u v h3
          · exact hfH 1 (by simp [helpRel, hins]) u v h4
          · exact hfH 2 (by simp [helpRel, hins]) u v h5
          · exact hfH 3 (by simp [helpRel, hins]) u v h6
          · exact hfH 4 (by simp [helpRel, hins]) u v h7
          · exact hfH 5 (by simp [helpRel, hins]) u v h8
        | rNot r =>
          simp only [hins, List.mem_append] at hrest
          rcases hrest with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [c, Sum.elim_inr, buildCol, stepWRel, hins]
              intro h; have := σ.injective h
              cases hb : stateAt prog xRel α t.val r <;>
                (simp only [hb, xRel, boolCol, Bool.not_false, Bool.not_true, ite_true] at this; revert this; decide)
            · rw [hcur t.val (by omega) r]
              simp only [c, Sum.elim_inr, buildCol, stepWRel, hins]
              intro h; have := σ.injective h
              cases hb : stateAt prog xRel α t.val r <;>
                (simp only [hb, xRel, boolCol, Bool.not_false, Bool.not_true, ite_true] at this; revert this; decide)
          · exact hforce0 _ _ (by simp [c, buildCol, stepWRel, hins]) u v h2
          · exact hfH 0 (by simp [helpRel, hins]) u v h3
          · exact hfH 1 (by simp [helpRel, hins]) u v h4
          · exact hfH 2 (by simp [helpRel, hins]) u v h5
          · exact hfH 3 (by simp [helpRel, hins]) u v h6
          · exact hfH 4 (by simp [helpRel, hins]) u v h7
          · exact hfH 5 (by simp [helpRel, hins]) u v h8
        | rCopy src dst hne =>
          simp only [hins, List.mem_append] at hrest
          rcases hrest with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (try rw [hcur t.val (by omega) src]) <;>
              (simp only [c, Sum.elim_inr, buildCol, stepWRel, helpRel, hins, ite_true];
               intro h; have := σ.injective h;
               cases hb : stateAt prog xRel α t.val src <;>
                 (simp only [hb, xRel, boolCol, Bool.not_false, Bool.not_true, ite_true] at this; revert this; decide))
          · exact hfH 1 (by simp [helpRel, hins]) u v h2
          · exact hfH 2 (by simp [helpRel, hins]) u v h3
          · exact hfH 3 (by simp [helpRel, hins]) u v h4
          · exact hfH 4 (by simp [helpRel, hins]) u v h5
          · exact hfH 5 (by simp [helpRel, hins]) u v h6
        | rAnd r1 r2 hne =>
          have hv := gadget_and_valid (stateAt prog xRel α t.val r1) (stateAt prog xRel α t.val r2)
          simp only [hins, List.mem_append] at hrest
          rcases hrest with ((h0 | h1) | h2) | h3
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (try rw [hcur t.val (by omega) r1]) <;>
              (try rw [hcur t.val (by omega) r2]) <;>
              (simp only [c, Sum.elim_inr, buildCol, stepWRel, helpRel, hins,
                Fin.reduceEq, ↓reduceIte];
               intro h; have := σ.injective h; tauto)
          · exact hfH 4 (by simp [helpRel, hins]) u v h2
          · exact hfH 5 (by simp [helpRel, hins]) u v h3
        | rReadIn e d1 d2 hne =>
          have hv := gadget_dec_valid (xRel e)
          simp only [hins, List.mem_append] at hrest
          rcases hrest with (h0 | h1) | h2
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (try rw [hxRel e]) <;>
              (simp only [c, Sum.elim_inr, buildCol, stepWRel, helpRel, hins,
                Fin.reduceEq, ↓reduceIte];
               intro h; have := σ.injective h; tauto)
          · exact hfH 5 (by simp [helpRel, hins]) u v h2
        | rFreeTrit idx d1 d2 hne =>
          have hv := gadget_dec_valid (α idx)
          simp only [hins, List.mem_append] at hrest
          rcases hrest with h0 | h1
          · exact hpcopy _ _ u v h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [c, Sum.elim_inr, buildCol, stepWRel, helpRel, hins,
                Fin.reduceEq, ↓reduceIte];
               intro h; have := σ.injective h; tauto)
      · simp only [branchEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrest
        rcases hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hcur prog.length le_rfl outReg, stateAt_length]
          exact hbr1
        · exact hbr2
  intro u v hadj
  rcases hadj.2 with ⟨j, hj | hj⟩
  · exact hedge j u v hj
  · exact (hedge j v u hj).symm

lemma perm_of_triangle (c0 c1 c2 : ZMod 3) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    ∃ σ : Equiv.Perm (ZMod 3), σ 0 = c0 ∧ σ 1 = c1 ∧ σ 2 = c2 := by
  let f : ZMod 3 → ZMod 3 := fun x => if x = 0 then c0 else if x = 1 then c1 else c2
  have hz01 : (0 : ZMod 3) ≠ 1 := by decide
  have hz02 : (0 : ZMod 3) ≠ 2 := by decide
  have hz12 : (1 : ZMod 3) ≠ 2 := by decide
  have hf0 : f 0 = c0 := by simp [f]
  have hf1 : f 1 = c1 := by simp [f, hz01.symm]
  have hf2 : f 2 = c2 := by simp [f, hz02.symm, hz12.symm]
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · change f 0 = f 1 at hab; rw [hf0, hf1] at hab; exact absurd hab h01
    · change f 0 = f 2 at hab; rw [hf0, hf2] at hab; exact absurd hab h02
    · change f 1 = f 0 at hab; rw [hf1, hf0] at hab; exact absurd hab.symm h01
    · rfl
    · change f 1 = f 2 at hab; rw [hf1, hf2] at hab; exact absurd hab h12
    · change f 2 = f 0 at hab; rw [hf2, hf0] at hab; exact absurd hab.symm h02
    · change f 2 = f 1 at hab; rw [hf2, hf1] at hab; exact absurd hab.symm h12
    · rfl
  exact ⟨Equiv.ofBijective f hbij, hf0, hf1, hf2⟩

lemma compiledGraph_proper_uniq {E : Type} {R s : ℕ} (prog : List (RegInstr E R s))
    (outReg : Fin R) (freeStep : Fin s → Fin prog.length)
    (hfree : ∀ (t : Fin prog.length) (idx : Fin s), (getI prog t).freeTarget = some idx → freeStep idx = t)
    (x : E → ZMod 3) (y : VInt prog.length R → ZMod 3)
    (hprop : ∀ u v, (compiledGraph prog outReg).Adj u v →
      Sum.elim x y u ≠ Sum.elim x y v) :
    ∃ (σ : Equiv.Perm (ZMod 3)) (α : Fin s → ZMod 3) (br : ZMod 3),
      br ≠ σ (boolCol (execProg (fun e => σ.symm (x e)) α prog (fun _ => false) outReg)) ∧
      br ≠ σ 1 ∧
      y = buildCol prog x σ α br := by
  have hedge : ∀ (j : Fin (R + prog.length + 1)) (u v : E ⊕ VInt prog.length R),
      (u, v) ∈ stepEdgeList prog outReg j → u ≠ v → Sum.elim x y u ≠ Sum.elim x y v := by
    intro j u v hm hne
    exact hprop u v ⟨hne, j, Or.inl hm⟩
  have htri : y (.pal ⟨0, by omega⟩ 0) ≠ y (.pal ⟨0, by omega⟩ 1) ∧
      y (.pal ⟨0, by omega⟩ 0) ≠ y (.pal ⟨0, by omega⟩ 2) ∧
      y (.pal ⟨0, by omega⟩ 1) ≠ y (.pal ⟨0, by omega⟩ 2) := by
    have hmem_tri : ∀ a b, (a, b) ∈ initTriEdges (E := E) (T := prog.length) (R := R) →
        (a, b) ∈ stepEdgeList prog outReg ⟨0, by omega⟩ := by
      intro a b hab
      unfold stepEdgeList
      exact List.mem_append_left _ (by simp [hab])
    refine ⟨?_, ?_, ?_⟩
    · exact hedge ⟨0, by omega⟩ (Sum.inr (.pal ⟨0, by omega⟩ 0)) (Sum.inr (.pal ⟨0, by omega⟩ 1))
        (hmem_tri _ _ (by simp [initTriEdges])) (fun h => by cases h)
    · exact hedge ⟨0, by omega⟩ (Sum.inr (.pal ⟨0, by omega⟩ 0)) (Sum.inr (.pal ⟨0, by omega⟩ 2))
        (hmem_tri _ _ (by simp [initTriEdges])) (fun h => by cases h)
    · exact hedge ⟨0, by omega⟩ (Sum.inr (.pal ⟨0, by omega⟩ 1)) (Sum.inr (.pal ⟨0, by omega⟩ 2))
        (hmem_tri _ _ (by simp [initTriEdges])) (fun h => by cases h)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm_of_triangle _ _ _ htri.1 htri.2.1 htri.2.2
  have hpal0 : ∀ k : ZMod 3, y (.pal ⟨0, by omega⟩ k) = σ k := by
    intro k; fin_cases k
    · exact hσ0.symm
    · exact hσ1.symm
    · exact hσ2.symm
  have hpal : ∀ (t : Fin (R + prog.length + 1)) (k : ZMod 3), y (.pal t k) = σ k := by
    intro t
    rcases t with ⟨tv, htv⟩
    induction tv with
    | zero => exact hpal0
    | succ tv ih =>
      have hp := ih (by omega)
      have hpc : ∀ a b, (a, b) ∈ palCopyEdges (E := E) (T := prog.length) (R := R) tv (by omega) →
          a ≠ b → Sum.elim x y a ≠ Sum.elim x y b := by
        intro a b hab hne
        have hmem : (a, b) ∈ stepEdgeList prog outReg ⟨tv, by omega⟩ := by
          unfold stepEdgeList
          rw [List.mem_append]
          right
          split_ifs with h1 h2
          · unfold initStepEdges; exact List.mem_append_left _ hab
          · unfold progStepEdges
            have hEq : R + (tv - R) = tv := by dsimp only at h1 h2; omega
            have hab' : (a, b) ∈ palCopyEdges (E := E) (T := prog.length) (R := R) (R + (tv - R)) (by omega) := by
              simpa [palCopyEdges, hEq] using hab
            cases getI prog ⟨tv - R, by dsimp only at h1 h2; omega⟩ <;>
              (simp only [List.append_assoc]; exact List.mem_append_left _ hab')
          · dsimp only at h2; omega
        exact hedge ⟨tv, by omega⟩ a b hmem hne
      have hne_rel : ∀ (k1 k2 : ZMod 3), k1 ≠ k2 →
          σ.symm (y (.pal ⟨tv + 1, htv⟩ k1)) ≠ k2 := by
        intro k1 k2 h12 heq
        have hy : y (.pal ⟨tv + 1, htv⟩ k1) = σ k2 := by
          simpa using congrArg σ heq
        have hbad : Sum.elim x y (Sum.inr (.pal ⟨tv + 1, htv⟩ k1)) ≠
            Sum.elim x y (Sum.inr (.pal ⟨tv, by omega⟩ k2)) := by
          fin_cases k1 <;> fin_cases k2
          · exact absurd rfl h12
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 0)) (Sum.inr (.pal ⟨tv, by omega⟩ 1))
              (by simp [palCopyEdges]) (by simp)
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 0)) (Sum.inr (.pal ⟨tv, by omega⟩ 2))
              (by simp [palCopyEdges]) (by simp)
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 1)) (Sum.inr (.pal ⟨tv, by omega⟩ 0))
              (by simp [palCopyEdges]) (by simp)
          · exact absurd rfl h12
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 1)) (Sum.inr (.pal ⟨tv, by omega⟩ 2))
              (by simp [palCopyEdges]) (by simp)
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 2)) (Sum.inr (.pal ⟨tv, by omega⟩ 0))
              (by simp [palCopyEdges]) (by simp)
          · exact hpc (Sum.inr (.pal ⟨tv + 1, htv⟩ 2)) (Sum.inr (.pal ⟨tv, by omega⟩ 1))
              (by simp [palCopyEdges]) (by simp)
          · exact absurd rfl h12
        apply hbad
        simp only [Sum.elim_inr, hy, hp]
      have huniq := gadget_palCopy_uniq
        (σ.symm (y (.pal ⟨tv + 1, htv⟩ 0)))
        (σ.symm (y (.pal ⟨tv + 1, htv⟩ 1)))
        (σ.symm (y (.pal ⟨tv + 1, htv⟩ 2)))
        (hne_rel 0 1 (by decide)) (hne_rel 0 2 (by decide))
        (hne_rel 1 0 (by decide)) (hne_rel 1 2 (by decide))
        (hne_rel 2 0 (by decide)) (hne_rel 2 1 (by decide))
      intro k; fin_cases k
      · change y (.pal ⟨tv + 1, htv⟩ 0) = σ 0; simpa using congrArg σ huniq.1
      · change y (.pal ⟨tv + 1, htv⟩ 1) = σ 1; simpa using congrArg σ huniq.2.1
      · change y (.pal ⟨tv + 1, htv⟩ 2) = σ 2; simpa using congrArg σ huniq.2.2
  have hforce0_eq : ∀ (j : Fin (R + prog.length + 1)) (v : VInt prog.length R),
      (∀ a b, (a, b) ∈ forceP0 (E := E) j (Sum.inr v) → (a, b) ∈ stepEdgeList prog outReg j) →
      (∀ k : ZMod 3, v ≠ .pal j k) →
      y v = σ 0 := by
    intro j v hm hne
    have h1 : σ.symm (y v) ≠ 1 := by
      intro heq
      have hy : y v = σ 1 := by simpa using congrArg σ heq
      have hbad := hedge j (Sum.inr v) (Sum.inr (.pal j 1)) (hm _ _ (by simp [forceP0]))
        (by simp [hne 1])
      exact hbad (by simp [hy, hpal])
    have h2 : σ.symm (y v) ≠ 2 := by
      intro heq
      have hy : y v = σ 2 := by simpa using congrArg σ heq
      have hbad := hedge j (Sum.inr v) (Sum.inr (.pal j 2)) (hm _ _ (by simp [forceP0]))
        (by simp [hne 2])
      exact hbad (by simp [hy, hpal])
    have h0 := gadget_forceP0_uniq (σ.symm (y v)) h1 h2
    simpa using congrArg σ h0
  have hinitW : ∀ r : Fin R, y (.initW r) = σ 0 := by
    intro r
    refine hforce0_eq ⟨r.val, by omega⟩ (.initW r) ?_ (by intro k; simp)
    intro a b hab
    unfold stepEdgeList
    rw [List.mem_append]
    right
    simp only [r.isLt, ↓reduceDIte]
    unfold initStepEdges
    exact List.mem_append_right _ hab
  let α : Fin s → ZMod 3 := fun idx => σ.symm (y (.help (freeStep idx) 5))
  let xRel : E → ZMod 3 := fun e => σ.symm (x e)
  have hstep_all : ∀ (k : ℕ) (hk : k ≤ prog.length),
      (∀ r : Fin R, Sum.elim x y (wireVert (curWireAt prog k hk r)) =
        σ (boolCol (stateAt prog xRel α k r))) ∧
      (∀ (t : Fin prog.length), t.val < k →
        (∀ slot, y (.stepW t slot) = σ (stepWRel prog xRel α t slot)) ∧
        (∀ i, y (.help t i) = σ (helpRel prog xRel α t i))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun r => ?_, fun t ht => by omega⟩
      simp [curWireAt, wireVert, hinitW, stateAt_zero, boolCol]
    | succ k ih =>
      intro hk
      obtain ⟨ihCur, ihPrev⟩ := ih (by omega)
      let t : Fin prog.length := ⟨k, by omega⟩
      let j : Fin (R + prog.length + 1) := ⟨R + k, by omega⟩
      have hpe_mem : ∀ a b, (a, b) ∈ progStepEdges prog t → (a, b) ∈ stepEdgeList prog outReg j := by
        intro a b hab
        unfold stepEdgeList
        rw [List.mem_append]; right
        have h1 : ¬ j.val < R := by dsimp only [j]; omega
        have h2 : j.val < R + prog.length := by dsimp only [j]; omega
        simp only [h1, h2, ↓reduceDIte]
        have ht_eq : (⟨j.val - R, by omega⟩ : Fin prog.length) = t := Fin.ext (by dsimp only [t, j]; omega)
        rw [ht_eq]; exact hab
      have hne_pair : ∀ a b, (a, b) ∈ progStepEdges prog t → a ≠ b →
          Sum.elim x y a ≠ Sum.elim x y b :=
        fun a b hab hne => hedge j a b (hpe_mem a b hab) hne
      have hrel_ne : ∀ (a b : E ⊕ VInt prog.length R),
          (a, b) ∈ progStepEdges prog t → a ≠ b →
          σ.symm (Sum.elim x y a) ≠ σ.symm (Sum.elim x y b) := by
        intro a b hab hne hEq
        exact hne_pair a b hab hne (σ.symm.injective hEq)
      have hrel_pal : ∀ k0 : ZMod 3, σ.symm (y (.pal j k0)) = k0 := by
        intro k0; simp [hpal]
      have hrel_cur : ∀ r : Fin R,
          σ.symm (Sum.elim x y (wireVert (curWireAt prog k (by omega) r))) =
            boolCol (stateAt prog xRel α k r) := by
        intro r; rw [ihCur r]; simp
      have hrel_in : ∀ e : E, σ.symm (Sum.elim x y (Sum.inl e)) = xRel e := fun _ => rfl
      have hcur_ne_stepW : ∀ (r : Fin R) (slot : Bool),
          wireVert (E := E) (curWireAt prog k (by omega) r) ≠ Sum.inr (.stepW t slot) := by
        intro r slot hEq
        have hb := wireBorn_curWireAt_lt prog k (by omega) r
        cases hcw : curWireAt prog k (by omega) r with
        | inl _ => rw [hcw] at hEq; simp [wireVert] at hEq
        | inr tb =>
          rcases tb with ⟨t0, b0⟩
          rw [hcw] at hEq hb
          simp only [wireVert, Sum.inr.injEq, VInt.stepW.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          simp [wireBorn, t] at hb
      have hcur_ne_help : ∀ (r : Fin R) (i : Fin 6),
          wireVert (E := E) (curWireAt prog k (by omega) r) ≠ Sum.inr (.help t i) := by
        intro r i hEq
        cases hcw : curWireAt prog k (by omega) r <;> (rw [hcw] at hEq; simp [wireVert] at hEq)
      have ht_res : (∀ slot, y (.stepW t slot) = σ (stepWRel prog xRel α t slot)) ∧
          (∀ i, y (.help t i) = σ (helpRel prog xRel α t i)) := by
        have hforce_h : ∀ i : Fin 6,
            (∀ a b, (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.help t i)) → (a, b) ∈ progStepEdges prog t) →
            y (.help t i) = σ 0 :=
          fun i hi => hforce0_eq j (.help t i) (fun a b hab => hpe_mem a b (hi a b hab)) (by intro _; simp)
        have hforce_w1 :
            (∀ a b, (a, b) ∈ forceP0 ⟨R + t.val, by omega⟩ (Sum.inr (.stepW t true)) → (a, b) ∈ progStepEdges prog t) →
            y (.stepW t true) = σ 0 :=
          fun hw => hforce0_eq j (.stepW t true) (fun a b hab => hpe_mem a b (hw a b hab)) (by intro _; simp)
        let pw0 : E ⊕ VInt prog.length R := Sum.inr (.stepW t false)
        let pw1 : E ⊕ VInt prog.length R := Sum.inr (.stepW t true)
        let ph : Fin 6 → E ⊕ VInt prog.length R := fun i => Sum.inr (.help t i)
        let pp : ZMod 3 → E ⊕ VInt prog.length R := fun k0 => Sum.inr (.pal j k0)
        cases hins : getI prog t with
        | rConst dst b =>
          have h1 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have h2 : σ.symm (y (.stepW t false)) ≠ (if b then 0 else 1) := by
            have := hrel_ne pw0 (pp (if b then 0 else 1))
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
            cases b <;> simpa [pw0, pp, hrel_pal] using this
          have hw0 : y (.stepW t false) = σ (boolCol b) := by
            simpa using congrArg σ (gadget_const_uniq b _ h1 h2)
          have hw1 : y (.stepW t true) = σ 0 :=
            hforce_w1 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins, hw0, hw1], fun i => ?_⟩
          simp only [helpRel, hins]
          fin_cases i
          · exact hforce_h 0 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 1 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 2 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 3 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 4 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 5 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
        | rNot r =>
          let po : E ⊕ VInt prog.length R := wireVert (curWireAt prog k (by omega) r)
          have h1 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have h2 : σ.symm (y (.stepW t false)) ≠ boolCol (stateAt prog xRel α k r) := by
            simpa [pw0, po, hrel_cur] using hrel_ne pw0 po
              (by unfold progStepEdges; simp [hins, pw0, po, t]) (Ne.symm (hcur_ne_stepW r false))
          have hw0 : y (.stepW t false) = σ (boolCol (!(stateAt prog xRel α k r))) := by
            simpa using congrArg σ (gadget_not_uniq _ _ h1 h2)
          have hw1 : y (.stepW t true) = σ 0 :=
            hforce_w1 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins, hw0, hw1, t], fun i => ?_⟩
          simp only [helpRel, hins]
          fin_cases i
          · exact hforce_h 0 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 1 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 2 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 3 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 4 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · exact hforce_h 5 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
        | rCopy src dst hne =>
          let po : E ⊕ VInt prog.length R := wireVert (curWireAt prog k (by omega) src)
          have e1 : σ.symm (y (.help t 0)) ≠ 2 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 0) (pp 2)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e2 : σ.symm (y (.help t 0)) ≠ boolCol (stateAt prog xRel α k src) := by
            simpa [ph, po, hrel_cur] using hrel_ne (ph 0) po
              (by unfold progStepEdges; simp [hins, ph, po, t]) (Ne.symm (hcur_ne_help src 0))
          have e3 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have e4 : σ.symm (y (.stepW t false)) ≠ σ.symm (y (.help t 0)) := by
            simpa [pw0, ph] using hrel_ne pw0 (ph 0)
              (by unfold progStepEdges; simp [hins, pw0, ph, t]) (by simp [pw0, ph])
          have e5 : σ.symm (y (.stepW t true)) ≠ 2 := by
            simpa [pw1, pp, hrel_pal] using hrel_ne pw1 (pp 2)
              (by unfold progStepEdges; simp [hins, pw1, pp, j, t]) (by simp [pw1, pp])
          have e6 : σ.symm (y (.stepW t true)) ≠ σ.symm (y (.help t 0)) := by
            simpa [pw1, ph] using hrel_ne pw1 (ph 0)
              (by unfold progStepEdges; simp [hins, pw1, ph, t]) (by simp [pw1, ph])
          have hu := gadget_copy_uniq _ _ _ _ e1 e2 e3 e4 e5 e6
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins, t] <;>
            [simpa using congrArg σ hu.1; simpa using congrArg σ hu.2.1], fun i => ?_⟩
          fin_cases i
          · simp only [helpRel, hins, t]
            simpa using congrArg σ hu.2.2
          · simp only [helpRel, hins]; exact hforce_h 1 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · simp only [helpRel, hins]; exact hforce_h 2 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · simp only [helpRel, hins]; exact hforce_h 3 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · simp only [helpRel, hins]; exact hforce_h 4 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · simp only [helpRel, hins]; exact hforce_h 5 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
        | rAnd r1 r2 hne =>
          let po1 : E ⊕ VInt prog.length R := wireVert (curWireAt prog k (by omega) r1)
          let po2 : E ⊕ VInt prog.length R := wireVert (curWireAt prog k (by omega) r2)
          have e1 : σ.symm (y (.help t 0)) ≠ 2 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 0) (pp 2)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e2 : σ.symm (y (.help t 0)) ≠ boolCol (stateAt prog xRel α k r2) := by
            simpa [ph, po2, hrel_cur] using hrel_ne (ph 0) po2
              (by unfold progStepEdges; simp [hins, ph, po2, t]) (Ne.symm (hcur_ne_help r2 0))
          have e3 : σ.symm (y (.stepW t true)) ≠ 2 := by
            simpa [pw1, pp, hrel_pal] using hrel_ne pw1 (pp 2)
              (by unfold progStepEdges; simp [hins, pw1, pp, j, t]) (by simp [pw1, pp])
          have e4 : σ.symm (y (.stepW t true)) ≠ σ.symm (y (.help t 0)) := by
            simpa [pw1, ph] using hrel_ne pw1 (ph 0)
              (by unfold progStepEdges; simp [hins, pw1, ph, t]) (by simp [pw1, ph])
          have e5 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have e6 : σ.symm (y (.help t 1)) ≠ 0 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 1) (pp 0)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e7 : σ.symm (y (.help t 1)) ≠ boolCol (stateAt prog xRel α k r1) := by
            simpa [ph, po1, hrel_cur] using hrel_ne (ph 1) po1
              (by unfold progStepEdges; simp [hins, ph, po1, t]) (Ne.symm (hcur_ne_help r1 1))
          have e8 : σ.symm (y (.help t 1)) ≠ σ.symm (y (.stepW t false)) := by
            simpa [ph, pw0] using hrel_ne (ph 1) pw0
              (by unfold progStepEdges; simp [hins, ph, pw0, t]) (by simp [ph, pw0])
          have e9 : σ.symm (y (.help t 2)) ≠ boolCol (stateAt prog xRel α k r2) := by
            simpa [ph, po2, hrel_cur] using hrel_ne (ph 2) po2
              (by unfold progStepEdges; simp [hins, ph, po2, t]) (Ne.symm (hcur_ne_help r2 2))
          have e10 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.stepW t false)) := by
            simpa [ph, pw0] using hrel_ne (ph 2) pw0
              (by unfold progStepEdges; simp [hins, ph, pw0, t]) (by simp [ph, pw0])
          have e11 : σ.symm (y (.help t 3)) ≠ 1 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 3) (pp 1)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e12 : σ.symm (y (.help t 3)) ≠ boolCol (stateAt prog xRel α k r1) := by
            simpa [ph, po1, hrel_cur] using hrel_ne (ph 3) po1
              (by unfold progStepEdges; simp [hins, ph, po1, t]) (Ne.symm (hcur_ne_help r1 3))
          have e13 : σ.symm (y (.help t 1)) ≠ σ.symm (y (.help t 2)) := by
            simpa [ph] using hrel_ne (ph 1) (ph 2)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e14 : σ.symm (y (.help t 1)) ≠ σ.symm (y (.help t 3)) := by
            simpa [ph] using hrel_ne (ph 1) (ph 3)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have hu := gadget_and_uniq _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins, t] <;>
            [simpa using congrArg σ hu.1; simpa using congrArg σ hu.2.1], fun i => ?_⟩
          fin_cases i
          · simp only [helpRel, hins, t]; simpa using congrArg σ hu.2.2.1
          · simp only [helpRel, hins, t]; simpa using congrArg σ hu.2.2.2.1
          · simp only [helpRel, hins, t]; simpa using congrArg σ hu.2.2.2.2.1
          · simp only [helpRel, hins, t]; simpa using congrArg σ hu.2.2.2.2.2
          · simp only [helpRel, hins]
            exact hforce_h 4 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
          · simp only [helpRel, hins]
            exact hforce_h 5 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
        | rReadIn e d1 d2 hne =>
          let px : E ⊕ VInt prog.length R := Sum.inl e
          have e1 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have e2 : σ.symm (y (.stepW t true)) ≠ 2 := by
            simpa [pw1, pp, hrel_pal] using hrel_ne pw1 (pp 2)
              (by unfold progStepEdges; simp [hins, pw1, pp, j, t]) (by simp [pw1, pp])
          have e3 : σ.symm (y (.help t 0)) ≠ 1 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 0) (pp 1)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e4 : σ.symm (y (.help t 0)) ≠ xRel e := by
            simpa [ph, px, xRel] using hrel_ne (ph 0) px
              (by unfold progStepEdges; simp [hins, ph, px, t]) (by simp [ph, px])
          have e5 : σ.symm (y (.help t 1)) ≠ 2 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 1) (pp 2)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e6 : σ.symm (y (.help t 1)) ≠ xRel e := by
            simpa [ph, px, xRel] using hrel_ne (ph 1) px
              (by unfold progStepEdges; simp [hins, ph, px, t]) (by simp [ph, px])
          have e7 : σ.symm (y (.help t 1)) ≠ σ.symm (y (.stepW t false)) := by
            simpa [ph, pw0] using hrel_ne (ph 1) pw0
              (by unfold progStepEdges; simp [hins, ph, pw0, t]) (by simp [ph, pw0])
          have e8 : σ.symm (y (.help t 0)) ≠ σ.symm (y (.help t 1)) := by
            simpa [ph] using hrel_ne (ph 0) (ph 1)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e9 : σ.symm (y (.help t 2)) ≠ 0 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 2) (pp 0)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e10 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.stepW t true)) := by
            simpa [ph, pw1] using hrel_ne (ph 2) pw1
              (by unfold progStepEdges; simp [hins, ph, pw1, t]) (by simp [ph, pw1])
          have e11 : σ.symm (y (.help t 3)) ≠ 0 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 3) (pp 0)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e12 : σ.symm (y (.help t 3)) ≠ xRel e := by
            simpa [ph, px, xRel] using hrel_ne (ph 3) px
              (by unfold progStepEdges; simp [hins, ph, px, t]) (by simp [ph, px])
          have e13 : σ.symm (y (.help t 4)) ≠ 1 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 4) (pp 1)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e14 : σ.symm (y (.help t 4)) ≠ xRel e := by
            simpa [ph, px, xRel] using hrel_ne (ph 4) px
              (by unfold progStepEdges; simp [hins, ph, px, t]) (by simp [ph, px])
          have e15 : σ.symm (y (.help t 4)) ≠ σ.symm (y (.stepW t true)) := by
            simpa [ph, pw1] using hrel_ne (ph 4) pw1
              (by unfold progStepEdges; simp [hins, ph, pw1, t]) (by simp [ph, pw1])
          have e16 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.help t 3)) := by
            simpa [ph] using hrel_ne (ph 2) (ph 3)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e17 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.help t 4)) := by
            simpa [ph] using hrel_ne (ph 2) (ph 4)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have hu := gadget_dec_uniq _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins] <;>
            [simpa using congrArg σ hu.1; simpa using congrArg σ hu.2.1], fun i => ?_⟩
          fin_cases i
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.2.2
          · simp only [helpRel, hins]
            exact hforce_h 5 (fun a b hab => by unfold progStepEdges; simp [hins, t, hab])
        | rFreeTrit idx d1 d2 hne =>
          have hft : freeStep idx = t := hfree t idx (by simp [RegInstr.freeTarget, hins])
          have hα : σ.symm (y (.help t 5)) = α idx := by simp [α, hft]
          have e1 : σ.symm (y (.stepW t false)) ≠ 2 := by
            simpa [pw0, pp, hrel_pal] using hrel_ne pw0 (pp 2)
              (by unfold progStepEdges; simp [hins, pw0, pp, j, t]) (by simp [pw0, pp])
          have e2 : σ.symm (y (.stepW t true)) ≠ 2 := by
            simpa [pw1, pp, hrel_pal] using hrel_ne pw1 (pp 2)
              (by unfold progStepEdges; simp [hins, pw1, pp, j, t]) (by simp [pw1, pp])
          have e3 : σ.symm (y (.help t 0)) ≠ 1 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 0) (pp 1)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e4 : σ.symm (y (.help t 0)) ≠ α idx := by
            simpa [ph, hα] using hrel_ne (ph 0) (ph 5)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e5 : σ.symm (y (.help t 1)) ≠ 2 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 1) (pp 2)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e6 : σ.symm (y (.help t 1)) ≠ α idx := by
            simpa [ph, hα] using hrel_ne (ph 1) (ph 5)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e7 : σ.symm (y (.help t 1)) ≠ σ.symm (y (.stepW t false)) := by
            simpa [ph, pw0] using hrel_ne (ph 1) pw0
              (by unfold progStepEdges; simp [hins, ph, pw0, t]) (by simp [ph, pw0])
          have e8 : σ.symm (y (.help t 0)) ≠ σ.symm (y (.help t 1)) := by
            simpa [ph] using hrel_ne (ph 0) (ph 1)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e9 : σ.symm (y (.help t 2)) ≠ 0 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 2) (pp 0)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e10 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.stepW t true)) := by
            simpa [ph, pw1] using hrel_ne (ph 2) pw1
              (by unfold progStepEdges; simp [hins, ph, pw1, t]) (by simp [ph, pw1])
          have e11 : σ.symm (y (.help t 3)) ≠ 0 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 3) (pp 0)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e12 : σ.symm (y (.help t 3)) ≠ α idx := by
            simpa [ph, hα] using hrel_ne (ph 3) (ph 5)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e13 : σ.symm (y (.help t 4)) ≠ 1 := by
            simpa [ph, pp, hrel_pal] using hrel_ne (ph 4) (pp 1)
              (by unfold progStepEdges; simp [hins, ph, pp, j, t]) (by simp [ph, pp])
          have e14 : σ.symm (y (.help t 4)) ≠ α idx := by
            simpa [ph, hα] using hrel_ne (ph 4) (ph 5)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e15 : σ.symm (y (.help t 4)) ≠ σ.symm (y (.stepW t true)) := by
            simpa [ph, pw1] using hrel_ne (ph 4) pw1
              (by unfold progStepEdges; simp [hins, ph, pw1, t]) (by simp [ph, pw1])
          have e16 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.help t 3)) := by
            simpa [ph] using hrel_ne (ph 2) (ph 3)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have e17 : σ.symm (y (.help t 2)) ≠ σ.symm (y (.help t 4)) := by
            simpa [ph] using hrel_ne (ph 2) (ph 4)
              (by unfold progStepEdges; simp [hins, ph, t]) (by simp [ph])
          have hu := gadget_dec_uniq _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
          refine ⟨fun slot => by cases slot <;> simp [stepWRel, hins] <;>
            [simpa using congrArg σ hu.1; simpa using congrArg σ hu.2.1], fun i => ?_⟩
          fin_cases i
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.2.1
          · simp only [helpRel, hins]; simpa using congrArg σ hu.2.2.2.2.2.2
          · simp only [helpRel, hins]; simpa using congrArg σ hα
      refine ⟨fun r => ?_, fun t' ht' => ?_⟩
      · have hst := stateAt_succ prog xRel α t
        dsimp only [t] at hst
        rw [hst]
        change Sum.elim x y
          (wireVert (if r = (getI prog t).slot0 then Sum.inr (t, false)
                     else if (getI prog t).slot1 = some r then Sum.inr (t, true)
                     else curWireAt prog k (by omega) r)) = _
        cases hins : getI prog t with
        | rConst dst b =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr : r = dst
          · subst hr; simp [wireVert, ht_res.1 false, stepWRel, hins]
          · simp [hr, ihCur r]
        | rNot r0 =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr : r = r0
          · subst hr; simp [wireVert, ht_res.1 false, stepWRel, hins, t]
          · simp [hr, ihCur r]
        | rCopy src dst hne =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr1 : r = src
          · subst hr1; simp [hne, wireVert, ht_res.1 false, stepWRel, hins, t]
          · by_cases hr2 : r = dst
            · subst hr2; simp [hr1, wireVert, ht_res.1 true, stepWRel, hins, t]
            · have hne2 : some dst ≠ some r := fun h => hr2 (Option.some.inj h).symm
              simp [hr1, hr2, hne2, ihCur r]
        | rAnd r1 r2 hne =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr1 : r = r1
          · subst hr1; simp [wireVert, ht_res.1 false, stepWRel, hins, t]
          · by_cases hr2 : r = r2
            · subst hr2; simp [hr1, wireVert, ht_res.1 true, stepWRel, hins, t]
            · have hne2 : some r2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
              simp [hr1, hne2, ihCur r]
        | rReadIn e d1 d2 hne =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr1 : r = d1
          · subst hr1; simp [wireVert, ht_res.1 false, stepWRel, hins]
          · by_cases hr2 : r = d2
            · subst hr2; simp [hr1, wireVert, ht_res.1 true, stepWRel, hins]
            · have hne2 : some d2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
              simp [hr1, hr2, hne2, ihCur r]
        | rFreeTrit idx d1 d2 hne =>
          simp only [RegInstr.slot0, RegInstr.slot1, execInstr]
          by_cases hr1 : r = d1
          · subst hr1; simp [wireVert, ht_res.1 false, stepWRel, hins]
          · by_cases hr2 : r = d2
            · subst hr2; simp [hr1, wireVert, ht_res.1 true, stepWRel, hins]
            · have hne2 : some d2 ≠ some r := fun h => hr2 (Option.some.inj h).symm
              simp [hr1, hr2, hne2, ihCur r]
      · by_cases hlt : t'.val < k
        · exact ihPrev t' hlt
        · have heq : t' = t := Fin.ext (by dsimp only [t]; omega)
          subst heq
          exact ht_res
  obtain ⟨hfinal_cur, hall_steps⟩ := hstep_all prog.length le_rfl
  let lastJ : Fin (R + prog.length + 1) := ⟨R + prog.length, by omega⟩
  have hbr_edge1 : Sum.elim x y (Sum.inr .branch) ≠
      Sum.elim x y (wireVert (curWireAt prog prog.length le_rfl outReg)) := by
    have hmem : (Sum.inr .branch, wireVert (curWireAt prog prog.length le_rfl outReg)) ∈
        stepEdgeList prog outReg lastJ := by
      unfold stepEdgeList
      rw [List.mem_append]; right
      have h1 : ¬ lastJ.val < R := by dsimp only [lastJ]; omega
      have h2 : ¬ lastJ.val < R + prog.length := by dsimp only [lastJ]; omega
      simp only [h1, h2, ↓reduceDIte]
      simp [branchEdges]
    have hne : (Sum.inr .branch : E ⊕ VInt prog.length R) ≠
        wireVert (curWireAt prog prog.length le_rfl outReg) := by
      cases curWireAt prog prog.length le_rfl outReg <;> simp [wireVert]
    exact hedge lastJ _ _ hmem hne
  have hbr_edge2 : y .branch ≠ σ 1 := by
    have hmem : (Sum.inr .branch, Sum.inr (.pal lastJ 1)) ∈
        stepEdgeList prog outReg lastJ := by
      unfold stepEdgeList
      rw [List.mem_append]; right
      have h1 : ¬ lastJ.val < R := by dsimp only [lastJ]; omega
      have h2 : ¬ lastJ.val < R + prog.length := by dsimp only [lastJ]; omega
      simp only [h1, h2, ↓reduceDIte]
      simp [branchEdges, lastJ]
    have hbad := hedge lastJ _ _ hmem (by simp)
    simpa [hpal] using hbad
  rw [hfinal_cur outReg, stateAt_length] at hbr_edge1
  refine ⟨σ, α, y .branch, hbr_edge1, hbr_edge2, ?_⟩
  funext v
  cases v with
  | pal t k => exact hpal t k
  | initW r => exact hinitW r
  | stepW t slot => exact (hall_steps t t.isLt).1 slot
  | help t i => exact (hall_steps t t.isLt).2 i
  | branch => rfl

lemma compiledGraph_coloring_count {E : Type} [Fintype E] {R s : ℕ}
    (prog : List (RegInstr E R s)) (outReg : Fin R)
    (freeStep : Fin s → Fin prog.length)
    (hfree : ∀ (t : Fin prog.length) (idx : Fin s), (getI prog t).freeTarget = some idx → freeStep idx = t)
    (hfree_hit : ∀ idx : Fin s, (getI prog (freeStep idx)).freeTarget = some idx)
    (x : E → ZMod 3)
    [DecidablePred (fun y : VInt prog.length R → ZMod 3 =>
      ∀ u v, (compiledGraph prog outReg).Adj u v →
        Sum.elim x y u ≠ Sum.elim x y v)] :
    (Finset.univ.filter (fun y : VInt prog.length R → ZMod 3 =>
      ∀ u v, (compiledGraph prog outReg).Adj u v →
        Sum.elim x y u ≠ Sum.elim x y v)).card =
    ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
      if execProg (fun e => σ.symm (x e)) α prog (fun _ => false) outReg then 2 else 1 := by
  let S := Finset.univ.filter (fun y : VInt prog.length R → ZMod 3 =>
    ∀ u v, (compiledGraph prog outReg).Adj u v →
      Sum.elim x y u ≠ Sum.elim x y v)
  let T := Σ (σ : Equiv.Perm (ZMod 3)) (α : Fin s → ZMod 3),
    {br : ZMod 3 // br ≠ σ (boolCol (execProg (fun e => σ.symm (x e)) α prog (fun _ => false) outReg)) ∧
      br ≠ σ 1}
  let toS : T → S := fun ⟨σ, α, ⟨br, hbr1, hbr2⟩⟩ =>
    ⟨buildCol prog x σ α br, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      buildCol_proper prog outReg x σ α br hbr1 hbr2⟩⟩
  have hbij : Function.Bijective toS := by
    constructor
    · rintro ⟨σ1, α1, ⟨br1, h1a, h1b⟩⟩ ⟨σ2, α2, ⟨br2, h2a, h2b⟩⟩ hEq
      have hfun : buildCol prog x σ1 α1 br1 = buildCol prog x σ2 α2 br2 :=
        congrArg Subtype.val hEq
      have hσ : σ1 = σ2 := by
        ext k
        have := congrFun hfun (.pal ⟨0, by omega⟩ k)
        simpa [buildCol] using this
      subst hσ
      have hα : α1 = α2 := by
        funext idx
        have h1 := congrFun hfun (.help (freeStep idx) 5)
        have hf := hfree_hit idx
        simp only [buildCol, helpRel] at h1
        cases hins : getI prog (freeStep idx) with
        | rFreeTrit idx' d1 d2 hne =>
          rw [hins] at hf
          simp only [RegInstr.freeTarget, Option.some.injEq] at hf
          subst hf
          simp only [hins, Fin.reduceEq, ↓reduceIte] at h1
          exact σ1.injective h1
        | rConst _ _ => simp [hins, RegInstr.freeTarget] at hf
        | rNot _ => simp [hins, RegInstr.freeTarget] at hf
        | rCopy _ _ _ => simp [hins, RegInstr.freeTarget] at hf
        | rAnd _ _ _ => simp [hins, RegInstr.freeTarget] at hf
        | rReadIn _ _ _ _ => simp [hins, RegInstr.freeTarget] at hf
      subst hα
      have hbr : br1 = br2 := by
        have := congrFun hfun .branch
        simpa [buildCol] using this
      subst hbr
      rfl
    · rintro ⟨y, hy⟩
      have hprop := (Finset.mem_filter.mp hy).2
      obtain ⟨σ, α, br, hbr1, hbr2, hyEq⟩ :=
        compiledGraph_proper_uniq prog outReg freeStep hfree x y hprop
      exact ⟨⟨σ, α, ⟨br, hbr1, hbr2⟩⟩, Subtype.ext hyEq.symm⟩
  have hcard1 : S.card = Fintype.card T := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_of_bijective hbij).symm
  rw [hcard1]
  simp only [T, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.card_subtype]
  exact card_branch_choices σ _

end CompilerLayer

section TransportLayer

lemma card_filter_eq_of_iff {α : Type*} [Fintype α] {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp Finset.univ).card = (@Finset.filter α q dq Finset.univ).card := by
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h a

def ReadsInOrder {E : Type} {R s : ℕ} (key : E → ℕ)
    (prog : List (RegInstr E R s)) (lo hi : ℕ) : Prop :=
  (∀ t : Fin prog.length, ∀ e : E, (getI prog t).readTarget = some e → lo ≤ key e ∧ key e < hi) ∧
  (∀ e : E, lo ≤ key e → key e < hi → ∃! t : Fin prog.length, (getI prog t).readTarget = some e) ∧
  (∀ t1 t2 : Fin prog.length, ∀ e1 e2 : E, t1.val < t2.val →
    (getI prog t1).readTarget = some e1 → (getI prog t2).readTarget = some e2 →
    key e1 < key e2)

def NoReads {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) : Prop :=
  ∀ t : Fin prog.length, (getI prog t).readTarget = none

def NoFrees {E : Type} {R s : ℕ} (prog : List (RegInstr E R s)) : Prop :=
  ∀ t : Fin prog.length, (getI prog t).freeTarget = none

lemma noReads_nil {E : Type} {R s : ℕ} : NoReads (E := E) (R := R) (s := s) [] := by
  intro t; exact absurd t.isLt (Nat.not_lt_zero _)

lemma noFrees_nil {E : Type} {R s : ℕ} : NoFrees (E := E) (R := R) (s := s) [] := by
  intro t; exact absurd t.isLt (Nat.not_lt_zero _)

lemma noReads_cons {E : Type} {R s : ℕ} (ins : RegInstr E R s) (p : List (RegInstr E R s))
    (h1 : ins.readTarget = none) (h2 : NoReads p) : NoReads (ins :: p) := by
  intro t
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero => exact h1
  | succ tv => exact h2 ⟨tv, Nat.lt_of_succ_lt_succ htv⟩

lemma noFrees_cons {E : Type} {R s : ℕ} (ins : RegInstr E R s) (p : List (RegInstr E R s))
    (h1 : ins.freeTarget = none) (h2 : NoFrees p) : NoFrees (ins :: p) := by
  intro t
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero => exact h1
  | succ tv => exact h2 ⟨tv, Nat.lt_of_succ_lt_succ htv⟩

lemma noReads_append {E : Type} {R s : ℕ} (p1 p2 : List (RegInstr E R s))
    (h1 : NoReads p1) (h2 : NoReads p2) : NoReads (p1 ++ p2) := by
  intro t
  unfold getI
  by_cases ht : t.val < p1.length
  · rw [List.getElem_append_left ht]; exact h1 ⟨t.val, ht⟩
  · have hge : p1.length ≤ t.val := Nat.le_of_not_lt ht
    rw [List.getElem_append_right hge]
    exact h2 ⟨t.val - p1.length, by have := t.isLt; simp at this; omega⟩

lemma noFrees_append {E : Type} {R s : ℕ} (p1 p2 : List (RegInstr E R s))
    (h1 : NoFrees p1) (h2 : NoFrees p2) : NoFrees (p1 ++ p2) := by
  intro t
  unfold getI
  by_cases ht : t.val < p1.length
  · rw [List.getElem_append_left ht]; exact h1 ⟨t.val, ht⟩
  · have hge : p1.length ≤ t.val := Nat.le_of_not_lt ht
    rw [List.getElem_append_right hge]
    exact h2 ⟨t.val - p1.length, by have := t.isLt; simp at this; omega⟩

lemma noReads_flatMap {α E : Type} {R s : ℕ} (L : List α) (f : α → List (RegInstr E R s))
    (hf : ∀ a ∈ L, NoReads (f a)) : NoReads (L.flatMap f) := by
  induction L with
  | nil => exact noReads_nil
  | cons a rest ih =>
    rw [List.flatMap_cons]
    exact noReads_append (f a) (rest.flatMap f)
      (hf a (List.mem_cons_self)) (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

lemma noFrees_flatMap {α E : Type} {R s : ℕ} (L : List α) (f : α → List (RegInstr E R s))
    (hf : ∀ a ∈ L, NoFrees (f a)) : NoFrees (L.flatMap f) := by
  induction L with
  | nil => exact noFrees_nil
  | cons a rest ih =>
    rw [List.flatMap_cons]
    exact noFrees_append (f a) (rest.flatMap f)
      (hf a (List.mem_cons_self)) (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

lemma readsInOrder_of_noReads {E : Type} {R s : ℕ} (key : E → ℕ)
    (prog : List (RegInstr E R s)) (k : ℕ) (h : NoReads prog) :
    ReadsInOrder key prog k k := by
  refine ⟨fun t e ht => by rw [h t] at ht; simp at ht,
    fun e h1 h2 => by omega,
    fun t1 _ e1 _ _ ht1 _ => by rw [h t1] at ht1; simp at ht1⟩

lemma noReads_of_forall {E : Type} {R s : ℕ} (p : List (RegInstr E R s))
    (h : ∀ ins ∈ p, ins.readTarget = none) : NoReads p := fun t => h _ (List.getElem_mem t.isLt)

lemma noFrees_of_forall {E : Type} {R s : ℕ} (p : List (RegInstr E R s))
    (h : ∀ ins ∈ p, ins.freeTarget = none) : NoFrees p := fun t => h _ (List.getElem_mem t.isLt)

lemma getI_append_left {α : Type*} (p1 p2 : List α) (t : Fin (p1 ++ p2).length) (h : t.val < p1.length) :
    getI (p1 ++ p2) t = getI p1 ⟨t.val, h⟩ := by
  unfold getI; exact List.getElem_append_left h

lemma getI_append_right {α : Type*} (p1 p2 : List α) (t : Fin (p1 ++ p2).length) (h : p1.length ≤ t.val) :
    getI (p1 ++ p2) t = getI p2 ⟨t.val - p1.length, by have htl : t.val < p1.length + p2.length := (by simpa only [List.length_append] using t.isLt); omega⟩ := by
  unfold getI; exact List.getElem_append_right h

lemma readsInOrder_single {E : Type} {R s : ℕ} (key : E → ℕ) (hkeyInj : Function.Injective key)
    (e0 : E) (d1 d2 : Fin R) (hne : d1 ≠ d2) :
    ReadsInOrder (s := s) key [RegInstr.rReadIn e0 d1 d2 hne] (key e0) (key e0 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t e ht
    have ht0 : t.val = 0 := by have := t.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega
    have he : e0 = e := by
      unfold getI at ht; simp [RegInstr.readTarget] at ht; exact ht
    subst he; omega
  · intro e h1 h2
    have hke : key e = key e0 := by omega
    have he : e = e0 := hkeyInj hke
    subst he
    refine ⟨⟨0, by simp⟩, by simp [getI, RegInstr.readTarget], fun t _ => ?_⟩
    apply Fin.ext; dsimp only; have := t.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega
  · intro t1 t2 _ _ hlt _ _
    have h1 := t1.isLt; have h2 := t2.isLt
    dsimp only [List.length_cons, List.length_nil] at h1 h2; omega

lemma readsInOrder_append_le {E : Type} {R s : ℕ} (key : E → ℕ)
    (p1 p2 : List (RegInstr E R s)) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ReadsInOrder key p1 a b) (h2 : ReadsInOrder key p2 b c) :
    ReadsInOrder key (p1 ++ p2) a c := by
  rcases h1 with ⟨h1b, h1u, h1o⟩
  rcases h2 with ⟨h2b, h2u, h2o⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t e ht
    by_cases hlt : t.val < p1.length
    · rw [getI_append_left p1 p2 t hlt] at ht
      have hb := h1b ⟨t.val, hlt⟩ e ht
      omega
    · have hge : p1.length ≤ t.val := Nat.le_of_not_lt hlt
      rw [getI_append_right p1 p2 t hge] at ht
      have htl : t.val < p1.length + p2.length := by simpa only [List.length_append] using t.isLt
      have hb := h2b ⟨t.val - p1.length, by omega⟩ e ht
      omega
  · intro e ha hc
    by_cases hlt : key e < b
    · obtain ⟨t1, ht1, huniq1⟩ := h1u e ha hlt
      let t1' : Fin (p1 ++ p2).length := ⟨t1.val, by rw [List.length_append]; have := t1.isLt; omega⟩
      refine ⟨t1', ?_, ?_⟩
      · have ht1' : t1'.val < p1.length := t1.isLt
        change (getI (p1 ++ p2) t1').readTarget = some e
        rw [getI_append_left p1 p2 t1' ht1']
        exact ht1
      · intro t' ht'
        by_cases hlt' : t'.val < p1.length
        · rw [getI_append_left p1 p2 t' hlt'] at ht'
          have hu := huniq1 ⟨t'.val, hlt'⟩ ht'
          have hval : t'.val = t1.val := congrArg Fin.val hu
          exact Fin.ext hval
        · have hge : p1.length ≤ t'.val := Nat.le_of_not_lt hlt'
          rw [getI_append_right p1 p2 t' hge] at ht'
          have htl : t'.val < p1.length + p2.length := by simpa only [List.length_append] using t'.isLt
          have := h2b ⟨t'.val - p1.length, by omega⟩ e ht'
          omega
    · have hge_b : b ≤ key e := Nat.le_of_not_lt hlt
      obtain ⟨t2, ht2, huniq2⟩ := h2u e hge_b hc
      let t2' : Fin (p1 ++ p2).length := ⟨p1.length + t2.val, by rw [List.length_append]; have := t2.isLt; omega⟩
      refine ⟨t2', ?_, ?_⟩
      · have ht2' : p1.length ≤ t2'.val := Nat.le_add_right p1.length t2.val
        change (getI (p1 ++ p2) t2').readTarget = some e
        rw [getI_append_right p1 p2 t2' ht2']
        have htl : t2'.val < p1.length + p2.length := by simpa only [List.length_append] using t2'.isLt
        have heq : (⟨t2'.val - p1.length, by omega⟩ : Fin p2.length) = t2 :=
          Fin.ext (Nat.add_sub_cancel_left p1.length t2.val)
        rw [heq]; exact ht2
      · intro t' ht'
        by_cases hlt' : t'.val < p1.length
        · rw [getI_append_left p1 p2 t' hlt'] at ht'
          have := h1b ⟨t'.val, hlt'⟩ e ht'
          omega
        · have hge : p1.length ≤ t'.val := Nat.le_of_not_lt hlt'
          rw [getI_append_right p1 p2 t' hge] at ht'
          have htl : t'.val < p1.length + p2.length := by simpa only [List.length_append] using t'.isLt
          have hu := huniq2 ⟨t'.val - p1.length, by omega⟩ ht'
          have hval := congrArg Fin.val hu
          dsimp only at hval
          exact Fin.ext (by dsimp only [t2']; omega)
  · intro t1 t2 e1 e2 hlt ht1 ht2
    by_cases h1lt : t1.val < p1.length <;> by_cases h2lt : t2.val < p1.length
    · rw [getI_append_left p1 p2 t1 h1lt] at ht1
      rw [getI_append_left p1 p2 t2 h2lt] at ht2
      exact h1o ⟨t1.val, h1lt⟩ ⟨t2.val, h2lt⟩ e1 e2 hlt ht1 ht2
    · rw [getI_append_left p1 p2 t1 h1lt] at ht1
      have hge2 : p1.length ≤ t2.val := Nat.le_of_not_lt h2lt
      rw [getI_append_right p1 p2 t2 hge2] at ht2
      have htl2 : t2.val < p1.length + p2.length := by simpa only [List.length_append] using t2.isLt
      have hb1 := h1b ⟨t1.val, h1lt⟩ e1 ht1
      have hb2 := h2b ⟨t2.val - p1.length, by omega⟩ e2 ht2
      omega
    · omega
    · have hge1 : p1.length ≤ t1.val := Nat.le_of_not_lt h1lt
      have hge2 : p1.length ≤ t2.val := Nat.le_of_not_lt h2lt
      rw [getI_append_right p1 p2 t1 hge1] at ht1
      rw [getI_append_right p1 p2 t2 hge2] at ht2
      have htl1 : t1.val < p1.length + p2.length := by simpa only [List.length_append] using t1.isLt
      have htl2 : t2.val < p1.length + p2.length := by simpa only [List.length_append] using t2.isLt
      exact h2o ⟨t1.val - p1.length, by omega⟩
        ⟨t2.val - p1.length, by omega⟩ e1 e2
        (by dsimp only; omega) ht1 ht2

lemma readsInOrder_range_flatMap {E : Type} {R s : ℕ} (key : E → ℕ)
    (k step base : ℕ) (f : Fin k → List (RegInstr E R s))
    (hf : ∀ i : Fin k, ReadsInOrder key (f i) (base + i.val * step) (base + (i.val + 1) * step)) :
    ReadsInOrder key ((List.finRange k).flatMap f) base (base + k * step) := by
  induction k generalizing base with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, zero_mul, add_zero]
    exact readsInOrder_of_noReads key [] base noReads_nil
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have h0 : ReadsInOrder key (f 0) base (base + step) := by
      simpa using hf 0
    have hrest : ReadsInOrder key ((List.finRange k).flatMap (fun i => f i.succ))
        (base + step) (base + step + k * step) := by
      apply ih (base + step) (fun i => f i.succ)
      intro i
      have hi := hf i.succ
      have h1 : base + i.succ.val * step = base + step + i.val * step := by
        simp only [Fin.val_succ]; ring
      have h2 : base + (i.succ.val + 1) * step = base + step + (i.val + 1) * step := by
        simp only [Fin.val_succ]; ring
      rwa [h1, h2] at hi
    have hend : base + step + k * step = base + (k + 1) * step := by ring
    rw [hend] at hrest
    exact readsInOrder_append_le key _ _ base (base + step) (base + (k + 1) * step)
      (by omega) (by omega) h0 hrest

lemma transport_compiled {E : Type} [Fintype E] [DecidableEq E]
    (key : E → ℕ) (keyMax : ℕ) (hkeyLt : ∀ e : E, key e < keyMax)
    {R s : ℕ} (prog : List (RegInstr E R s)) (outReg : Fin R)
    (hRead : ReadsInOrder key prog 0 keyMax)
    (freeStep : Fin s → Fin prog.length)
    (hfree : ∀ (t : Fin prog.length) (idx : Fin s), (getI prog t).freeTarget = some idx → freeStep idx = t)
    (hfree_hit : ∀ idx : Fin s, (getI prog (freeStep idx)).freeTarget = some idx) :
    ∃ (a m : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (bag : Fin m → Finset (E ⊕ Fin a)) (mark : E → Fin m),
      a = 4 * R + 11 * prog.length + 4 ∧
      m = R + prog.length + 1 ∧
      (∀ (d : DecidableRel G.Adj) (v : E ⊕ Fin a),
        (@Finset.filter _ (fun u => G.Adj v u) (fun u => d v u) Finset.univ).card ≤ 180) ∧
      (∀ (f : Fintype G.edgeSet),
        (@SimpleGraph.edgeFinset _ G f).card ≤ 30 * (R + prog.length + 1)) ∧
      (∀ j, (bag j).card ≤ R + 17) ∧
      (∀ v, ∃ j, v ∈ bag j) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
      Function.Injective mark ∧ (∀ i j, key i < key j → mark i < mark j) ∧
      (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      ∀ (x : E → ZMod 3)
        (dp : DecidablePred (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)),
        (@Finset.filter _ (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u) dp Finset.univ).card =
        ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
          if execProg (fun e => σ.symm (x e)) α prog (fun _ => false) outReg then 2 else 1 := by
  classical
  have hexMark : ∀ e : E, ∃ t : Fin prog.length, (getI prog t).readTarget = some e := fun e =>
    (hRead.2.1 e (Nat.zero_le _) (hkeyLt e)).exists
  let markT : E → Fin prog.length := fun e => Classical.choose (hexMark e)
  have hmarkT_spec : ∀ e : E, (getI prog (markT e)).readTarget = some e := fun e =>
    Classical.choose_spec (hexMark e)
  have hmarkT_uniq : ∀ (t : Fin prog.length) (e : E),
      (getI prog t).readTarget = some e → markT e = t := by
    intro t e ht
    have hu := hRead.2.1 e (Nat.zero_le _) (hkeyLt e)
    exact (hu.unique (hmarkT_spec e) ht)
  have hmarkT_inj : Function.Injective markT := by
    intro e1 e2 hEq
    have h1 := hmarkT_spec e1
    have h2 := hmarkT_spec e2
    rw [hEq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hmarkT_mono : ∀ e1 e2 : E, key e1 < key e2 → (markT e1).val < (markT e2).val := by
    intro e1 e2 hlt
    by_contra hge
    have hle : (markT e2).val ≤ (markT e1).val := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with heq | hlt2
    · have : e2 = e1 := hmarkT_inj (Fin.ext heq)
      subst this; exact lt_irrefl _ hlt
    · have := hRead.2.2 (markT e2) (markT e1) e2 e1 hlt2 (hmarkT_spec e2) (hmarkT_spec e1)
      omega
  let a := 4 * R + 11 * prog.length + 4
  let m := R + prog.length + 1
  let eInt : VInt prog.length R ≃ Fin a :=
    (Fintype.equivFin (VInt prog.length R)).trans (finCongr (card_VInt prog.length R))
  let eV : (E ⊕ VInt prog.length R) ≃ (E ⊕ Fin a) := Equiv.sumCongr (Equiv.refl E) eInt
  let G0 := compiledGraph prog outReg
  let G : SimpleGraph (E ⊕ Fin a) := G0.map eV.toEmbedding
  let bag : Fin m → Finset (E ⊕ Fin a) := fun j => (compiledBag prog markT j).map eV.toEmbedding
  let mark : E → Fin m := fun e => ⟨R + (markT e).val, by have := (markT e).isLt; omega⟩
  have hG_adj : ∀ u v : E ⊕ Fin a, G.Adj u v ↔ G0.Adj (eV.symm u) (eV.symm v) := by
    intro u v
    simp only [G, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a1, b1, hab, rfl, rfl⟩
      simpa using hab
    · intro hab
      exact ⟨eV.symm u, eV.symm v, hab, eV.apply_symm_apply u, eV.apply_symm_apply v⟩
  have hbag_mem : ∀ j (v : E ⊕ Fin a), v ∈ bag j ↔ eV.symm v ∈ compiledBag prog markT j := by
    intro j v
    simp only [bag, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hw; exact ⟨eV.symm v, hw, eV.apply_symm_apply v⟩
  refine ⟨a, m, G, bag, mark, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d v
    rw [card_filter_eq_of_iff (fun u => d v u) (fun u => Classical.propDecidable (G.Adj v u)) (fun _ => Iff.rfl)]
    have h1 : (@Finset.filter _ (fun u : E ⊕ Fin a => G.Adj v u)
          (fun u => Classical.propDecidable (G.Adj v u)) Finset.univ).card =
        (Finset.univ.filter (fun u : E ⊕ VInt prog.length R => G0.Adj (eV.symm v) u)).card := by
      have heq : @Finset.filter _ (fun u : E ⊕ Fin a => G.Adj v u)
            (fun u => Classical.propDecidable (G.Adj v u)) Finset.univ =
          (Finset.univ.filter (fun u : E ⊕ VInt prog.length R => G0.Adj (eV.symm v) u)).map eV.toEmbedding := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, hG_adj]
        constructor
        · intro hu; exact ⟨eV.symm u, hu, eV.apply_symm_apply u⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [heq, Finset.card_map]
    rw [h1]
    exact compiledGraph_deg_le prog outReg markT hmarkT_uniq (eV.symm v)
  · intro f
    have hsub : @SimpleGraph.edgeFinset _ G f ⊆ G0.edgeFinset.image (Sym2.map eV) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        refine Finset.mem_image.mpr ⟨s(eV.symm u, eV.symm v),
          SimpleGraph.mem_edgeFinset.mpr ((hG_adj u v).mp he), ?_⟩
        simp
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (card_edgeFinset_compiledGraph prog outReg))
  · intro j
    rw [show (bag j).card = (compiledBag prog markT j).card from Finset.card_map _]
    exact compiledBag_card_le prog markT hmarkT_inj j
  · intro v
    obtain ⟨j, hj⟩ := compiledBag_cover prog markT (eV.symm v)
    exact ⟨j, (hbag_mem j v).mpr hj⟩
  · intro v u hvu
    obtain ⟨j, hv, hu⟩ := compiledGraph_adj_in_bag prog outReg markT hmarkT_uniq _ _ ((hG_adj v u).mp hvu)
    exact ⟨j, (hbag_mem j v).mpr hv, (hbag_mem j u).mpr hu⟩
  · intro i j k hij hjk v hi hk
    exact (hbag_mem j v).mpr (compiledBag_running prog markT i j k hij hjk _
      ((hbag_mem i v).mp hi) ((hbag_mem k v).mp hk))
  · intro e1 e2 hEq
    have hv := congrArg Fin.val hEq
    dsimp only [mark] at hv
    exact hmarkT_inj (Fin.ext (by omega))
  · intro e1 e2 hlt
    change (mark e1).val < (mark e2).val
    dsimp only [mark]
    have := hmarkT_mono e1 e2 hlt
    omega
  · intro e j
    rw [hbag_mem]
    have hev : eV.symm (Sum.inl e) = Sum.inl e := rfl
    rw [hev]
    exact compiledBag_inl_iff prog markT e j
  · intro x dp
    rw [card_filter_eq_of_iff dp (fun _ => Classical.propDecidable _) (fun _ => Iff.rfl)]
    let S1 := @Finset.filter _ (fun y : Fin a → ZMod 3 =>
      ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u) (fun _ => Classical.propDecidable _) Finset.univ
    let S2 := Finset.univ.filter (fun y : VInt prog.length R → ZMod 3 =>
      ∀ v u, G0.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)
    have hcard_eq : S1.card = S2.card := by
      let eFun : (VInt prog.length R → ZMod 3) ≃ (Fin a → ZMod 3) :=
        Equiv.arrowCongr eInt (Equiv.refl (ZMod 3))
      have hmap : S1 = S2.map eFun.toEmbedding := by
        ext y
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro hy
          refine ⟨y ∘ eInt, fun v u hvu => ?_, ?_⟩
          · have hadj : G.Adj (eV v) (eV u) := (hG_adj (eV v) (eV u)).mpr (by simpa using hvu)
            have hne := hy (eV v) (eV u) hadj
            cases v <;> cases u <;> simpa [eV] using hne
          · funext z; simp [eFun]
        · rintro ⟨y0, hy0, rfl⟩ v u hvu
          have hvu0 := (hG_adj v u).mp hvu
          have hne := hy0 (eV.symm v) (eV.symm u) hvu0
          cases v <;> cases u <;> simpa [eV, eFun] using hne
      rw [hmap, Finset.card_map]
    change S1.card = _
    rw [hcard_eq]
    exact compiledGraph_coloring_count prog outReg freeStep hfree hfree_hit x

end TransportLayer

section MacroLayer

def holdsTrit {R : ℕ} (st : Fin R → Bool) (p : Fin R × Fin R) (v : ZMod 3) : Prop :=
  st p.1 = decide (v = 1) ∧ st p.2 = decide (v = 2)

def mkPair (R k : ℕ) (hk : k + 1 < R) : Fin R × Fin R :=
  (⟨k, by omega⟩, ⟨k + 1, hk⟩)

def mOr {E : Type} {R s : ℕ} (r1 r2 : Fin R) (hne : r1 ≠ r2) : List (RegInstr E R s) :=
  [.rNot r1, .rNot r2, .rAnd r1 r2 hne, .rNot r1, .rNot r2]

lemma mOr_noReads {E : Type} {R s : ℕ} (r1 r2 : Fin R) (hne : r1 ≠ r2) :
    NoReads (E := E) (s := s) (mOr r1 r2 hne) := by
  repeat (apply noReads_cons; rfl)
  exact noReads_nil

lemma mOr_noFrees {E : Type} {R s : ℕ} (r1 r2 : Fin R) (hne : r1 ≠ r2) :
    NoFrees (E := E) (s := s) (mOr r1 r2 hne) := by
  repeat (apply noFrees_cons; rfl)
  exact noFrees_nil

lemma mOr_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (r1 r2 : Fin R) (hne : r1 ≠ r2) (st : Fin R → Bool) :
    execProg x α (mOr r1 r2 hne) st =
      fun r => if r = r1 then (st r1 || st r2) else st r := by
  funext r
  simp only [mOr, execProg, List.foldl_cons, List.foldl_nil, execInstr]
  by_cases h1 : r = r1
  · subst h1; simp [hne, hne.symm]
  · by_cases h2 : r = r2
    · subst h2; simp [hne.symm]
    · simp [h1, h2]

def mSetTrit {E : Type} {R s : ℕ} (p : Fin R × Fin R) (v : ZMod 3) : List (RegInstr E R s) :=
  [.rConst p.1 (decide (v = 1)), .rConst p.2 (decide (v = 2))]

lemma mSetTrit_noReads {E : Type} {R s : ℕ} (p : Fin R × Fin R) (v : ZMod 3) :
    NoReads (E := E) (s := s) (mSetTrit p v) := by
  repeat (apply noReads_cons; rfl)
  exact noReads_nil

lemma mSetTrit_noFrees {E : Type} {R s : ℕ} (p : Fin R × Fin R) (v : ZMod 3) :
    NoFrees (E := E) (s := s) (mSetTrit p v) := by
  repeat (apply noFrees_cons; rfl)
  exact noFrees_nil

lemma mSetTrit_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (p : Fin R × Fin R) (hp : p.1 ≠ p.2) (v : ZMod 3) (st : Fin R → Bool) :
    holdsTrit (execProg x α (mSetTrit p v) st) p v ∧
    ∀ r, r ≠ p.1 → r ≠ p.2 → execProg x α (mSetTrit p v) st r = st r := by
  refine ⟨⟨?_, ?_⟩, fun r h1 h2 => ?_⟩
  · simp [mSetTrit, execProg, execInstr, hp]
  · simp [mSetTrit, execProg, execInstr]
  · simp [mSetTrit, execProg, execInstr, h1, h2]

def mCopyTrit {E : Type} {R s : ℕ} (src dst : Fin R × Fin R)
    (h1 : src.1 ≠ dst.1) (h2 : src.2 ≠ dst.2) : List (RegInstr E R s) :=
  [.rCopy src.1 dst.1 h1, .rCopy src.2 dst.2 h2]

lemma mCopyTrit_noReads {E : Type} {R s : ℕ} (src dst : Fin R × Fin R)
    (h1 : src.1 ≠ dst.1) (h2 : src.2 ≠ dst.2) :
    NoReads (E := E) (s := s) (mCopyTrit src dst h1 h2) := by
  repeat (apply noReads_cons; rfl)
  exact noReads_nil

lemma mCopyTrit_noFrees {E : Type} {R s : ℕ} (src dst : Fin R × Fin R)
    (h1 : src.1 ≠ dst.1) (h2 : src.2 ≠ dst.2) :
    NoFrees (E := E) (s := s) (mCopyTrit src dst h1 h2) := by
  repeat (apply noFrees_cons; rfl)
  exact noFrees_nil

lemma mCopyTrit_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (src dst : Fin R × Fin R) (h1 : src.1 ≠ dst.1) (h2 : src.2 ≠ dst.2)
    (hd : dst.1 ≠ dst.2) (h12 : src.2 ≠ dst.1)
    (v : ZMod 3) (st : Fin R → Bool) (hsrc : holdsTrit st src v) :
    holdsTrit (execProg x α (mCopyTrit src dst h1 h2) st) dst v ∧
    ∀ r, r ≠ dst.1 → r ≠ dst.2 → execProg x α (mCopyTrit src dst h1 h2) st r = st r := by
  refine ⟨⟨?_, ?_⟩, fun r hr1 hr2 => ?_⟩
  · simp [mCopyTrit, execProg, execInstr, hd, hsrc.1]
  · simp [mCopyTrit, execProg, execInstr, h12, hsrc.2]
  · simp [mCopyTrit, execProg, execInstr, hr1, hr2]

def mNegTrit {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) (hne : p.1 ≠ p.2) : List (RegInstr E R s) :=
  let s0 : Fin R := ⟨1, by omega⟩
  [.rCopy p.1 s0 (by intro h; have := congrArg Fin.val h; dsimp only [s0] at this; omega),
   .rCopy p.2 p.1 hne.symm,
   .rCopy s0 p.2 (by intro h; have := congrArg Fin.val h; dsimp only [s0] at this; omega)]

lemma mNegTrit_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) (hne : p.1 ≠ p.2) :
    NoReads (E := E) (s := s) (mNegTrit hR p hp1 hp2 hne) := by
  repeat (apply noReads_cons; rfl)
  exact noReads_nil

lemma mNegTrit_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) (hne : p.1 ≠ p.2) :
    NoFrees (E := E) (s := s) (mNegTrit hR p hp1 hp2 hne) := by
  repeat (apply noFrees_cons; rfl)
  exact noFrees_nil

lemma zmod3_neg_decide (v : ZMod 3) :
    decide (-v = 1) = decide (v = 2) ∧ decide (-v = 2) = decide (v = 1) := by
  fin_cases v <;> decide

lemma mNegTrit_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) (hne : p.1 ≠ p.2)
    (v : ZMod 3) (st : Fin R → Bool) (hp : holdsTrit st p v) :
    holdsTrit (execProg x α (mNegTrit hR p hp1 hp2 hne) st) p (-v) ∧
    ∀ r : Fin R, (r.val = 0 ∨ 6 ≤ r.val) → r ≠ p.1 → r ≠ p.2 →
      execProg x α (mNegTrit hR p hp1 hp2 hne) st r = st r := by
  have h1s : p.1 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have h2s : p.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have hnd := zmod3_neg_decide v
  refine ⟨⟨?_, ?_⟩, fun r hr hr1 hr2 => ?_⟩
  · simp [mNegTrit, execProg, execInstr, hne, h2s, hp.2, hnd.1]
  · simp [mNegTrit, execProg, execInstr, h1s.symm, hp.1, hnd.2]
  · have hrs : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    simp [mNegTrit, execProg, execInstr, hr1, hr2, hrs]

def mAddTritInto {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val) :
    List (RegInstr E R s) :=
  let s0 : Fin R := ⟨1, by omega⟩
  let s1 : Fin R := ⟨2, by omega⟩
  let s2 : Fin R := ⟨3, by omega⟩
  let s3 : Fin R := ⟨4, by omega⟩
  let s4 : Fin R := ⟨5, by omega⟩
  let ne_a1 (k : Fin R) (hk : k.val ≤ 5) : a.1 ≠ k := fun h => by have := congrArg Fin.val h; omega
  let ne_a2 (k : Fin R) (hk : k.val ≤ 5) : a.2 ≠ k := fun h => by have := congrArg Fin.val h; omega
  let ne_b1 (k : Fin R) (hk : k.val ≤ 5) : b.1 ≠ k := fun h => by have := congrArg Fin.val h; omega
  let ne_b2 (k : Fin R) (hk : k.val ≤ 5) : b.2 ≠ k := fun h => by have := congrArg Fin.val h; omega
  [.rCopy a.1 s0 (ne_a1 s0 (by dsimp only [s0]; omega))] ++ mOr s0 a.2 (ne_a2 s0 (by dsimp only [s0]; omega)).symm ++ [.rNot s0] ++
  [.rCopy b.1 s1 (ne_b1 s1 (by dsimp only [s1]; omega))] ++ mOr s1 b.2 (ne_b2 s1 (by dsimp only [s1]; omega)).symm ++ [.rNot s1] ++
  [.rCopy s0 s2 (by intro h; have := congrArg Fin.val h; dsimp only [s0, s2] at this; omega),
   .rAnd s2 b.1 (ne_b1 s2 (by dsimp only [s2]; omega)).symm,
   .rCopy a.1 s3 (ne_a1 s3 (by dsimp only [s3]; omega)),
   .rAnd s3 s1 (by intro h; have := congrArg Fin.val h; dsimp only [s3, s1] at this; omega)] ++
  mOr s2 s3 (by intro h; have := congrArg Fin.val h; dsimp only [s2, s3] at this; omega) ++
  [.rCopy a.2 s3 (ne_a2 s3 (by dsimp only [s3]; omega)),
   .rAnd s3 b.2 (ne_b2 s3 (by dsimp only [s3]; omega)).symm] ++
  mOr s2 s3 (by intro h; have := congrArg Fin.val h; dsimp only [s2, s3] at this; omega) ++
  [.rCopy s0 s4 (by intro h; have := congrArg Fin.val h; dsimp only [s0, s4] at this; omega),
   .rAnd s4 b.2 (ne_b2 s4 (by dsimp only [s4]; omega)).symm,
   .rCopy a.2 s3 (ne_a2 s3 (by dsimp only [s3]; omega)),
   .rAnd s3 s1 (by intro h; have := congrArg Fin.val h; dsimp only [s3, s1] at this; omega)] ++
  mOr s4 s3 (by intro h; have := congrArg Fin.val h; dsimp only [s4, s3] at this; omega) ++
  [.rCopy a.1 s3 (ne_a1 s3 (by dsimp only [s3]; omega)),
   .rAnd s3 b.1 (ne_b1 s3 (by dsimp only [s3]; omega)).symm] ++
  mOr s4 s3 (by intro h; have := congrArg Fin.val h; dsimp only [s4, s3] at this; omega) ++
  [.rCopy s2 a.1 (ne_a1 s2 (by dsimp only [s2]; omega)).symm,
   .rCopy s4 a.2 (ne_a2 s4 (by dsimp only [s4]; omega)).symm]

lemma mAddTritInto_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val) :
    (mAddTritInto (E := E) (s := s) hR a b ha1 ha2 hb1 hb2).length = 48 := by
  simp [mAddTritInto, mOr]

lemma mAddTritInto_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val) :
    NoReads (E := E) (s := s) (mAddTritInto hR a b ha1 ha2 hb1 hb2) := by
  unfold mAddTritInto mOr
  simp only [List.cons_append, List.nil_append]
  repeat (apply noReads_cons; rfl)
  exact noReads_nil

lemma mAddTritInto_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val) :
    NoFrees (E := E) (s := s) (mAddTritInto hR a b ha1 ha2 hb1 hb2) := by
  unfold mAddTritInto mOr
  simp only [List.cons_append, List.nil_append]
  repeat (apply noFrees_cons; rfl)
  exact noFrees_nil

lemma zmod3_add_bool (u v : ZMod 3) :
    let a1 := decide (u = 1); let a2 := decide (u = 2); let a0 := !a1 && !a2
    let b1 := decide (v = 1); let b2 := decide (v = 2); let b0 := !b1 && !b2
    ((a0 && b1) || (a1 && b0) || (a2 && b2)) = decide (u + v = 1) ∧
    ((a0 && b2) || (a2 && b0) || (a1 && b1)) = decide (u + v = 2) := by
  fin_cases u <;> fin_cases v <;> decide

lemma mAddTritInto_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (ha_ne : a.1 ≠ a.2) (u v : ZMod 3) (st : Fin R → Bool)
    (ha : holdsTrit st a u) (hb : holdsTrit st b v) :
    holdsTrit (execProg x α (mAddTritInto hR a b ha1 ha2 hb1 hb2) st) a (u + v) ∧
    ∀ r : Fin R, (r.val = 0 ∨ 6 ≤ r.val) → r ≠ a.1 → r ≠ a.2 →
      execProg x α (mAddTritInto hR a b ha1 ha2 hb1 hb2) st r = st r := by
  have hge6_ne : ∀ (r : Fin R) (k : ℕ) (hk : k < R), (r.val = 0 ∨ 6 ≤ r.val) → 1 ≤ k → k ≤ 5 →
      r ≠ ⟨k, hk⟩ := fun r k hk hr h1 h2 heq => by have := congrArg Fin.val heq; dsimp only at this; omega
  have ha1_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 5 → a.1 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
    hge6_ne a.1 k hk (Or.inr ha1) h1 h2
  have ha2_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 5 → a.2 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
    hge6_ne a.2 k hk (Or.inr ha2) h1 h2
  have hb1_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 5 → b.1 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
    hge6_ne b.1 k hk (Or.inr hb1) h1 h2
  have hb2_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 5 → b.2 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
    hge6_ne b.2 k hk (Or.inr hb2) h1 h2
  have hne_fin : ∀ {i j : ℕ} {hi : i < R} {hj : j < R}, i ≠ j →
      (⟨i, hi⟩ : Fin R) ≠ ⟨j, hj⟩ := fun hij heq => hij (congrArg Fin.val heq)
  unfold mAddTritInto
  simp only [execProg_append, mOr_spec, execProg_cons, execProg_nil, execInstr]
  have hz := zmod3_add_bool u v
  refine ⟨⟨?_, ?_⟩, fun r hr hr1 hr2 => ?_⟩
  · simp [ha_ne, ha1_ne, ha2_ne, hb1_ne, hb2_ne, hne_fin, ha.1, ha.2, hb.1, hb.2, hz.1]
  · have h5a1 : (⟨5, by omega⟩ : Fin R) ≠ a.1 := (ha1_ne 5 (by omega) (by omega) (by omega)).symm
    simp [h5a1, ha1_ne, ha2_ne, hb1_ne, hb2_ne, hne_fin, ha.1, ha.2, hb.1, hb.2, hz.2]
  · have hr_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 5 → r ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge6_ne r k hk hr h1 h2
    simp [hr1, hr2, hr_ne]

def mSubTritInto {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (hb_ne : b.1 ≠ b.2) : List (RegInstr E R s) :=
  mNegTrit hR b hb1 hb2 hb_ne ++
  mAddTritInto hR a b ha1 ha2 hb1 hb2 ++
  mNegTrit hR b hb1 hb2 hb_ne

lemma mSubTritInto_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (hb_ne : b.1 ≠ b.2) :
    (mSubTritInto (E := E) (s := s) hR a b ha1 ha2 hb1 hb2 hb_ne).length = 54 := by
  simp [mSubTritInto, mNegTrit, mAddTritInto_len]

lemma mSubTritInto_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (hb_ne : b.1 ≠ b.2) :
    NoReads (E := E) (s := s) (mSubTritInto hR a b ha1 ha2 hb1 hb2 hb_ne) :=
  noReads_append _ _ (noReads_append _ _ (mNegTrit_noReads _ _ _ _ _)
    (mAddTritInto_noReads _ _ _ _ _ _ _)) (mNegTrit_noReads _ _ _ _ _)

lemma mSubTritInto_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (hb_ne : b.1 ≠ b.2) :
    NoFrees (E := E) (s := s) (mSubTritInto hR a b ha1 ha2 hb1 hb2 hb_ne) :=
  noFrees_append _ _ (noFrees_append _ _ (mNegTrit_noFrees _ _ _ _ _)
    (mAddTritInto_noFrees _ _ _ _ _ _ _)) (mNegTrit_noFrees _ _ _ _ _)

lemma mSubTritInto_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 6 ≤ a.1.val) (ha2 : 6 ≤ a.2.val) (hb1 : 6 ≤ b.1.val) (hb2 : 6 ≤ b.2.val)
    (ha_ne : a.1 ≠ a.2) (hb_ne : b.1 ≠ b.2)
    (hdisj : a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (u v : ZMod 3) (st : Fin R → Bool)
    (ha : holdsTrit st a u) (hb : holdsTrit st b v) :
    holdsTrit (execProg x α (mSubTritInto hR a b ha1 ha2 hb1 hb2 hb_ne) st) a (u - v) ∧
    ∀ r : Fin R, (r.val = 0 ∨ 6 ≤ r.val) → r ≠ a.1 → r ≠ a.2 →
      execProg x α (mSubTritInto hR a b ha1 ha2 hb1 hb2 hb_ne) st r = st r := by
  unfold mSubTritInto
  simp only [execProg_append]
  set st1 := execProg x α (mNegTrit hR b hb1 hb2 hb_ne) st
  have h1 := mNegTrit_spec x α hR b hb1 hb2 hb_ne v st hb
  have ha1' : holdsTrit st1 a u :=
    ⟨by dsimp only [st1]; rw [h1.2 a.1 (Or.inr ha1) hdisj.1 hdisj.2.1]; exact ha.1,
     by dsimp only [st1]; rw [h1.2 a.2 (Or.inr ha2) hdisj.2.2.1 hdisj.2.2.2]; exact ha.2⟩
  set st2 := execProg x α (mAddTritInto hR a b ha1 ha2 hb1 hb2) st1
  have h2 := mAddTritInto_spec x α hR a b ha1 ha2 hb1 hb2 ha_ne u (-v) st1 ha1' h1.1
  have hb2' : holdsTrit st2 b (-v) :=
    ⟨by dsimp only [st2]; rw [h2.2 b.1 (Or.inr hb1) hdisj.1.symm hdisj.2.2.1.symm]; exact h1.1.1,
     by dsimp only [st2]; rw [h2.2 b.2 (Or.inr hb2) hdisj.2.1.symm hdisj.2.2.2.symm]; exact h1.1.2⟩
  have h3 := mNegTrit_spec x α hR b hb1 hb2 hb_ne (-v) st2 hb2'
  rw [neg_neg] at h3
  refine ⟨⟨?_, ?_⟩, fun r hr hr1 hr2 => ?_⟩
  · rw [h3.2 a.1 (Or.inr ha1) hdisj.1 hdisj.2.1]
    dsimp only [st2]
    simpa [sub_eq_add_neg] using h2.1.1
  · rw [h3.2 a.2 (Or.inr ha2) hdisj.2.2.1 hdisj.2.2.2]
    dsimp only [st2]
    simpa [sub_eq_add_neg] using h2.1.2
  · by_cases hrb1 : r = b.1
    · subst hrb1; exact h3.1.1.trans hb.1.symm
    · by_cases hrb2 : r = b.2
      · subst hrb2; exact h3.1.2.trans hb.2.symm
      · rw [h3.2 r hr hrb1 hrb2]
        dsimp only [st2, st1]
        rw [h2.2 r hr hr1 hr2]
        dsimp only [st1]
        exact h1.2 r hr hrb1 hrb2

def mAddScaledTritInto {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst coeff b : Fin R × Fin R)
    (hd1 : 9 ≤ dst.1.val) (hd2 : 9 ≤ dst.2.val)
    (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) : List (RegInstr E R s) :=
  let s0 : Fin R := ⟨1, by omega⟩
  let s1 : Fin R := ⟨2, by omega⟩
  let t1 : Fin R := ⟨6, by omega⟩
  let t2 : Fin R := ⟨7, by omega⟩
  let ne9 (r : Fin R) (hr : 9 ≤ r.val) (k : Fin R) (hk : k.val ≤ 7) : r ≠ k :=
    fun h => by have := congrArg Fin.val h; omega
  [.rCopy coeff.1 s0 (ne9 coeff.1 hc1 s0 (by dsimp only [s0]; omega)),
   .rAnd s0 b.1 (ne9 b.1 hb1 s0 (by dsimp only [s0]; omega)).symm,
   .rCopy coeff.2 s1 (ne9 coeff.2 hc2 s1 (by dsimp only [s1]; omega)),
   .rAnd s1 b.2 (ne9 b.2 hb2 s1 (by dsimp only [s1]; omega)).symm] ++
  mOr s0 s1 (by intro h; have := congrArg Fin.val h; dsimp only [s0, s1] at this; omega) ++
  [.rCopy s0 t1 (by intro h; have := congrArg Fin.val h; dsimp only [s0, t1] at this; omega),
   .rCopy coeff.1 s0 (ne9 coeff.1 hc1 s0 (by dsimp only [s0]; omega)),
   .rAnd s0 b.2 (ne9 b.2 hb2 s0 (by dsimp only [s0]; omega)).symm,
   .rCopy coeff.2 s1 (ne9 coeff.2 hc2 s1 (by dsimp only [s1]; omega)),
   .rAnd s1 b.1 (ne9 b.1 hb1 s1 (by dsimp only [s1]; omega)).symm] ++
  mOr s0 s1 (by intro h; have := congrArg Fin.val h; dsimp only [s0, s1] at this; omega) ++
  [.rCopy s0 t2 (by intro h; have := congrArg Fin.val h; dsimp only [s0, t2] at this; omega)] ++
  mAddTritInto hR dst (t1, t2) (by omega) (by omega) (by dsimp only [t1]; omega) (by dsimp only [t2]; omega)

lemma mAddScaledTritInto_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst coeff b : Fin R × Fin R)
    (hd1 : 9 ≤ dst.1.val) (hd2 : 9 ≤ dst.2.val)
    (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) :
    (mAddScaledTritInto (E := E) (s := s) hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2).length = 68 := by
  simp [mAddScaledTritInto, mOr, mAddTritInto_len]

lemma mAddScaledTritInto_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst coeff b : Fin R × Fin R)
    (hd1 : 9 ≤ dst.1.val) (hd2 : 9 ≤ dst.2.val)
    (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) :
    NoReads (E := E) (s := s) (mAddScaledTritInto hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2) := by
  unfold mAddScaledTritInto
  apply noReads_append
  · apply noReads_of_forall
    intro ins hins
    simp only [mOr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with ((((h|h)|h)|h)|h) <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact mAddTritInto_noReads _ _ _ _ _ _ _

lemma mAddScaledTritInto_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst coeff b : Fin R × Fin R)
    (hd1 : 9 ≤ dst.1.val) (hd2 : 9 ≤ dst.2.val)
    (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) :
    NoFrees (E := E) (s := s) (mAddScaledTritInto hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2) := by
  unfold mAddScaledTritInto
  apply noFrees_append
  · apply noFrees_of_forall
    intro ins hins
    simp only [mOr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with ((((h|h)|h)|h)|h) <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact mAddTritInto_noFrees _ _ _ _ _ _ _

lemma zmod3_mul_bool (u v : ZMod 3) :
    ((decide (u = 1) && decide (v = 1)) || (decide (u = 2) && decide (v = 2))) = decide (u * v = 1) ∧
    ((decide (u = 1) && decide (v = 2)) || (decide (u = 2) && decide (v = 1))) = decide (u * v = 2) := by
  fin_cases u <;> fin_cases v <;> decide

lemma mAddScaledTritInto_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (dst coeff b : Fin R × Fin R)
    (hd1 : 9 ≤ dst.1.val) (hd2 : 9 ≤ dst.2.val) (hd_ne : dst.1 ≠ dst.2)
    (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val)
    (u c0 v : ZMod 3) (st : Fin R → Bool)
    (hd : holdsTrit st dst u) (hc : holdsTrit st coeff c0) (hb : holdsTrit st b v) :
    holdsTrit (execProg x α (mAddScaledTritInto hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2) st) dst (u + c0 * v) ∧
    ∀ r : Fin R, (r.val = 0 ∨ 9 ≤ r.val) → r ≠ dst.1 → r ≠ dst.2 →
      execProg x α (mAddScaledTritInto hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2) st r = st r := by
  have hge9_ne : ∀ (r : Fin R) (k : ℕ) (hk : k < R), (r.val = 0 ∨ 9 ≤ r.val) → 1 ≤ k → k ≤ 7 →
      r ≠ ⟨k, hk⟩ := fun r k hk hr h1 h2 heq => by have := congrArg Fin.val heq; dsimp only at this; omega
  have hne_fin : ∀ {i j : ℕ} {hi : i < R} {hj : j < R}, i ≠ j →
      (⟨i, hi⟩ : Fin R) ≠ ⟨j, hj⟩ := fun hij heq => hij (congrArg Fin.val heq)
  let s0 : Fin R := ⟨1, by omega⟩
  let s1 : Fin R := ⟨2, by omega⟩
  let t1 : Fin R := ⟨6, by omega⟩
  let t2 : Fin R := ⟨7, by omega⟩
  let p1 : List (RegInstr E R s) :=
    [.rCopy coeff.1 s0 (hge9_ne coeff.1 1 (by omega) (Or.inr hc1) (by omega) (by omega)),
     .rAnd s0 b.1 (hge9_ne b.1 1 (by omega) (Or.inr hb1) (by omega) (by omega)).symm,
     .rCopy coeff.2 s1 (hge9_ne coeff.2 2 (by omega) (Or.inr hc2) (by omega) (by omega)),
     .rAnd s1 b.2 (hge9_ne b.2 2 (by omega) (Or.inr hb2) (by omega) (by omega)).symm] ++
    mOr s0 s1 (hne_fin (by decide)) ++
    [.rCopy s0 t1 (hne_fin (by decide)),
     .rCopy coeff.1 s0 (hge9_ne coeff.1 1 (by omega) (Or.inr hc1) (by omega) (by omega)),
     .rAnd s0 b.2 (hge9_ne b.2 1 (by omega) (Or.inr hb2) (by omega) (by omega)).symm,
     .rCopy coeff.2 s1 (hge9_ne coeff.2 2 (by omega) (Or.inr hc2) (by omega) (by omega)),
     .rAnd s1 b.1 (hge9_ne b.1 2 (by omega) (Or.inr hb1) (by omega) (by omega)).symm] ++
    mOr s0 s1 (hne_fin (by decide)) ++
    [.rCopy s0 t2 (hne_fin (by decide))]
  have hsplit : mAddScaledTritInto (E := E) (s := s) hR dst coeff b hd1 hd2 hc1 hc2 hb1 hb2 =
      p1 ++ mAddTritInto hR dst (t1, t2) (by omega) (by omega) (by dsimp only [t1]; omega) (by dsimp only [t2]; omega) := rfl
  rw [hsplit, execProg_append]
  set st1 := execProg x α p1 st
  have hst1_pres : ∀ r : Fin R, (r.val = 0 ∨ 9 ≤ r.val) → st1 r = st r := by
    intro r hr
    have hr_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 7 → r ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge9_ne r k hk hr h1 h2
    dsimp only [st1, p1, s0, s1, t1, t2]
    simp [execProg_append, mOr_spec, execProg_cons, execProg_nil, execInstr, hr_ne]
  have hst1_tmp : holdsTrit st1 (t1, t2) (c0 * v) := by
    have hz := zmod3_mul_bool c0 v
    have hc1_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 7 → coeff.1 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge9_ne coeff.1 k hk (Or.inr hc1) h1 h2
    have hc2_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 7 → coeff.2 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge9_ne coeff.2 k hk (Or.inr hc2) h1 h2
    have hb1_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 7 → b.1 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge9_ne b.1 k hk (Or.inr hb1) h1 h2
    have hb2_ne : ∀ k (hk : k < R), 1 ≤ k → k ≤ 7 → b.2 ≠ ⟨k, hk⟩ := fun k hk h1 h2 =>
      hge9_ne b.2 k hk (Or.inr hb2) h1 h2
    refine ⟨?_, ?_⟩ <;>
      (dsimp only [st1, p1, s0, s1, t1, t2];
       simp [execProg_append, mOr_spec, execProg_cons, execProg_nil, execInstr,
         hc1_ne, hc2_ne, hb1_ne, hb2_ne, hne_fin, hc.1, hc.2, hb.1, hb.2, hz.1, hz.2])
  have hst1_dst : holdsTrit st1 dst u :=
    ⟨by rw [hst1_pres dst.1 (Or.inr hd1)]; exact hd.1,
     by rw [hst1_pres dst.2 (Or.inr hd2)]; exact hd.2⟩
  have hadd := mAddTritInto_spec x α hR dst (t1, t2)
    (by omega) (by omega) (by dsimp only [t1]; omega) (by dsimp only [t2]; omega) hd_ne u (c0 * v) st1 hst1_dst hst1_tmp
  refine ⟨hadd.1, fun r hr hr1 hr2 => ?_⟩
  have hr6 : r.val = 0 ∨ 6 ≤ r.val := by rcases hr with h | h <;> [left; right] <;> omega
  rw [hadd.2 r hr6 hr1 hr2, hst1_pres r hr]

def mCheckTritZero {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) : List (RegInstr E R s) :=
  let ok : Fin R := ⟨0, by omega⟩
  let s0 : Fin R := ⟨1, by omega⟩
  [.rCopy p.1 s0 (by intro h; have := congrArg Fin.val h; dsimp only [s0] at this; omega)] ++
  mOr s0 p.2 (by intro h; have := congrArg Fin.val h; dsimp only [s0] at this; omega) ++
  [.rNot s0, .rAnd ok s0 (by intro h; have := congrArg Fin.val h; dsimp only [ok, s0] at this; omega)]

lemma mCheckTritZero_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) :
    (mCheckTritZero (E := E) (s := s) hR p hp1 hp2).length = 8 := by
  simp [mCheckTritZero, mOr]

lemma mCheckTritZero_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) :
    NoReads (E := E) (s := s) (mCheckTritZero hR p hp1 hp2) := by
  apply noReads_of_forall
  intro ins hins
  simp only [mCheckTritZero, mOr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with ((rfl | h) | h)
  · rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl

lemma mCheckTritZero_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (p : Fin R × Fin R)
    (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val) :
    NoFrees (E := E) (s := s) (mCheckTritZero hR p hp1 hp2) := by
  apply noFrees_of_forall
  intro ins hins
  simp only [mCheckTritZero, mOr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with ((rfl | h) | h)
  · rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl

lemma zmod3_isZero_bool (v : ZMod 3) :
    (!decide (v = 1) && !decide (v = 2)) = decide (v = 0) := by
  fin_cases v <;> decide

lemma mCheckTritZero_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (p : Fin R × Fin R) (hp1 : 6 ≤ p.1.val) (hp2 : 6 ≤ p.2.val)
    (v : ZMod 3) (st : Fin R → Bool) (hp : holdsTrit st p v) :
    execProg x α (mCheckTritZero hR p hp1 hp2) st ⟨0, by omega⟩ =
      (st ⟨0, by omega⟩ && decide (v = 0)) ∧
    ∀ r : Fin R, 6 ≤ r.val → execProg x α (mCheckTritZero hR p hp1 hp2) st r = st r := by
  have hp2_ne : p.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have h01 : (⟨0, by omega⟩ : Fin R) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  unfold mCheckTritZero
  simp only [execProg_append, mOr_spec, execProg_cons, execProg_nil, execInstr]
  refine ⟨?_, fun r hr => ?_⟩
  · simp [h01, hp2_ne, hp.1, hp.2, zmod3_isZero_bool]
  · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    simp [hr0, hr1]

def mCheckTritEq {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 9 ≤ a.1.val) (ha2 : 9 ≤ a.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) (hb_ne : b.1 ≠ b.2) : List (RegInstr E R s) :=
  let tmp : Fin R × Fin R := (⟨6, by omega⟩, ⟨7, by omega⟩)
  mCopyTrit a tmp (by intro h; have := congrArg Fin.val h; dsimp only [tmp] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only [tmp] at this; omega) ++
  mSubTritInto hR tmp b (by dsimp only [tmp]; omega) (by dsimp only [tmp]; omega)
    (by omega) (by omega) hb_ne ++
  mCheckTritZero hR tmp (by dsimp only [tmp]; omega) (by dsimp only [tmp]; omega)

lemma mCheckTritEq_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 9 ≤ a.1.val) (ha2 : 9 ≤ a.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) (hb_ne : b.1 ≠ b.2) :
    (mCheckTritEq (E := E) (s := s) hR a b ha1 ha2 hb1 hb2 hb_ne).length = 64 := by
  simp [mCheckTritEq, mCopyTrit, mSubTritInto_len, mCheckTritZero_len]

lemma mCheckTritEq_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 9 ≤ a.1.val) (ha2 : 9 ≤ a.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) (hb_ne : b.1 ≠ b.2) :
    NoReads (E := E) (s := s) (mCheckTritEq hR a b ha1 ha2 hb1 hb2 hb_ne) :=
  noReads_append _ _ (noReads_append _ _ (mCopyTrit_noReads _ _ _ _)
    (mSubTritInto_noReads _ _ _ _ _ _ _ _)) (mCheckTritZero_noReads _ _ _ _)

lemma mCheckTritEq_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 9 ≤ a.1.val) (ha2 : 9 ≤ a.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) (hb_ne : b.1 ≠ b.2) :
    NoFrees (E := E) (s := s) (mCheckTritEq hR a b ha1 ha2 hb1 hb2 hb_ne) :=
  noFrees_append _ _ (noFrees_append _ _ (mCopyTrit_noFrees _ _ _ _)
    (mSubTritInto_noFrees _ _ _ _ _ _ _ _)) (mCheckTritZero_noFrees _ _ _ _)

lemma mCheckTritEq_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (a b : Fin R × Fin R)
    (ha1 : 9 ≤ a.1.val) (ha2 : 9 ≤ a.2.val)
    (hb1 : 9 ≤ b.1.val) (hb2 : 9 ≤ b.2.val) (hb_ne : b.1 ≠ b.2)
    (u v : ZMod 3) (st : Fin R → Bool)
    (ha : holdsTrit st a u) (hb : holdsTrit st b v) :
    execProg x α (mCheckTritEq hR a b ha1 ha2 hb1 hb2 hb_ne) st ⟨0, by omega⟩ =
      (st ⟨0, by omega⟩ && decide (u = v)) ∧
    ∀ r : Fin R, 9 ≤ r.val → execProg x α (mCheckTritEq hR a b ha1 ha2 hb1 hb2 hb_ne) st r = st r := by
  let tmp : Fin R × Fin R := (⟨6, by omega⟩, ⟨7, by omega⟩)
  have hne_tmp : ∀ (r : Fin R), (r.val = 0 ∨ 9 ≤ r.val) → r ≠ tmp.1 ∧ r ≠ tmp.2 := fun r hr =>
    ⟨fun h => by have := congrArg Fin.val h; dsimp only [tmp] at this; omega,
     fun h => by have := congrArg Fin.val h; dsimp only [tmp] at this; omega⟩
  have htmp_ne : tmp.1 ≠ tmp.2 := fun h => by
    have := congrArg Fin.val h; dsimp only [tmp] at this; omega
  unfold mCheckTritEq
  simp only [execProg_append]
  set st1 := execProg x α (mCopyTrit a tmp (hne_tmp a.1 (Or.inr ha1)).1 (hne_tmp a.2 (Or.inr ha2)).2) st
  have h1 := mCopyTrit_spec x α a tmp (hne_tmp a.1 (Or.inr ha1)).1 (hne_tmp a.2 (Or.inr ha2)).2
    htmp_ne (hne_tmp a.2 (Or.inr ha2)).1 u st ha
  have hst1_b : holdsTrit st1 b v :=
    ⟨by dsimp only [st1]; rw [h1.2 b.1 (hne_tmp b.1 (Or.inr hb1)).1 (hne_tmp b.1 (Or.inr hb1)).2]; exact hb.1,
     by dsimp only [st1]; rw [h1.2 b.2 (hne_tmp b.2 (Or.inr hb2)).1 (hne_tmp b.2 (Or.inr hb2)).2]; exact hb.2⟩
  set st2 := execProg x α (mSubTritInto hR tmp b _ _ _ _ hb_ne) st1
  have h2 := mSubTritInto_spec x α hR tmp b (by dsimp only [tmp]; omega) (by dsimp only [tmp]; omega)
    (by omega) (by omega) htmp_ne hb_ne
    ⟨(hne_tmp b.1 (Or.inr hb1)).1.symm, (hne_tmp b.2 (Or.inr hb2)).1.symm,
     (hne_tmp b.1 (Or.inr hb1)).2.symm, (hne_tmp b.2 (Or.inr hb2)).2.symm⟩ u v st1 h1.1 hst1_b
  have h3 := mCheckTritZero_spec x α hR tmp (by dsimp only [tmp]; omega) (by dsimp only [tmp]; omega)
    (u - v) st2 h2.1
  have heq_sub : decide (u - v = 0) = decide (u = v) := by
    by_cases h : u = v <;> simp [h, sub_eq_zero]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [h3.1, heq_sub]
    dsimp only [st2]
    rw [h2.2 ⟨0, by omega⟩ (Or.inl rfl) (hne_tmp ⟨0, by omega⟩ (Or.inl rfl)).1
      (hne_tmp ⟨0, by omega⟩ (Or.inl rfl)).2]
    dsimp only [st1]
    rw [h1.2 ⟨0, by omega⟩ (hne_tmp ⟨0, by omega⟩ (Or.inl rfl)).1
      (hne_tmp ⟨0, by omega⟩ (Or.inl rfl)).2]
  · rw [h3.2 r (by omega)]
    dsimp only [st2]
    rw [h2.2 r (Or.inr (by omega)) (hne_tmp r (Or.inr hr)).1 (hne_tmp r (Or.inr hr)).2]
    dsimp only [st1]
    rw [h1.2 r (hne_tmp r (Or.inr hr)).1 (hne_tmp r (Or.inr hr)).2]

end MacroLayer

section VecMacroLayer

lemma execProg_finRange_flatMap {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (k : ℕ) (f : Fin k → List (RegInstr E R s)) (P : ℕ → (Fin R → Bool) → Prop)
    (st0 : Fin R → Bool) (h0 : P 0 st0)
    (hstep : ∀ (i : Fin k) (st : Fin R → Bool), P i.val st → P (i.val + 1) (execProg x α (f i) st)) :
    P k (execProg x α ((List.finRange k).flatMap f) st0) := by
  induction k generalizing P st0 with
  | zero => simpa [execProg] using h0
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, execProg_append]
    exact ih (fun i => f i.succ) (fun m st => P (m + 1) st)
      (execProg x α (f 0) st0) (hstep 0 st0 h0) (fun i st hi => hstep i.succ st hi)

lemma length_finRange_flatMap_le {α : Type*} (k B : ℕ) (f : Fin k → List α)
    (hf : ∀ i : Fin k, (f i).length ≤ B) :
    ((List.finRange k).flatMap f).length ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append]
    have h0 := hf 0
    have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
    calc (f 0).length + ((List.finRange k).flatMap (fun i => f i.succ)).length
        ≤ B + k * B := Nat.add_le_add h0 hrest
      _ = (k + 1) * B := by ring

def vecPair (R base s : ℕ) (hbound : base + 2 * s ≤ R) (u : Fin s) : Fin R × Fin R :=
  mkPair R (base + 2 * u.val) (by have := u.isLt; omega)

def holdsVec {R s : ℕ} (st : Fin R → Bool) (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) : Prop :=
  ∀ u : Fin s, holdsTrit st (vecPair R base s hbound u) (v u)

lemma vecPair_ne (R base s : ℕ) (hbound : base + 2 * s ≤ R) (u : Fin s) :
    (vecPair R base s hbound u).1 ≠ (vecPair R base s hbound u).2 := by
  intro h; have := congrArg Fin.val h; dsimp only [vecPair, mkPair] at this; omega

lemma vecPair_ne_of_outside (R base s : ℕ) (hbound : base + 2 * s ≤ R) (u : Fin s)
    (r : Fin R) (hr : r.val < base ∨ base + 2 * s ≤ r.val) :
    r ≠ (vecPair R base s hbound u).1 ∧ r ≠ (vecPair R base s hbound u).2 := by
  have hu := u.isLt
  constructor <;> (intro h; have := congrArg Fin.val h; dsimp only [vecPair, mkPair] at this; omega)

lemma vecPair_disj_coord (R base s : ℕ) (hbound : base + 2 * s ≤ R) (u1 u2 : Fin s) (hne : u1 ≠ u2) :
    (vecPair R base s hbound u1).1 ≠ (vecPair R base s hbound u2).1 ∧
    (vecPair R base s hbound u1).1 ≠ (vecPair R base s hbound u2).2 ∧
    (vecPair R base s hbound u1).2 ≠ (vecPair R base s hbound u2).1 ∧
    (vecPair R base s hbound u1).2 ≠ (vecPair R base s hbound u2).2 := by
  have hv : u1.val ≠ u2.val := fun h => hne (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; dsimp only [vecPair, mkPair] at this; omega)

lemma vecPair_disj_slot (R b1 b2 s : ℕ) (hb1 : b1 + 2 * s ≤ R) (hb2 : b2 + 2 * s ≤ R)
    (hdisj : b1 + 2 * s ≤ b2 ∨ b2 + 2 * s ≤ b1) (u1 u2 : Fin s) :
    (vecPair R b1 s hb1 u1).1 ≠ (vecPair R b2 s hb2 u2).1 ∧
    (vecPair R b1 s hb1 u1).1 ≠ (vecPair R b2 s hb2 u2).2 ∧
    (vecPair R b1 s hb1 u1).2 ≠ (vecPair R b2 s hb2 u2).1 ∧
    (vecPair R b1 s hb1 u1).2 ≠ (vecPair R b2 s hb2 u2).2 := by
  have hu1 := u1.isLt; have hu2 := u2.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; dsimp only [vecPair, mkPair] at this; omega)

def mVecSet {E : Type} {R s : ℕ} (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) :
    List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u => mSetTrit (vecPair R base s hbound u) (v u)

lemma mVecSet_len {E : Type} {R s : ℕ} (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) :
    (mVecSet (E := E) base hbound v).length ≤ 2 * s := by
  unfold mVecSet
  calc ((List.finRange s).flatMap fun u => mSetTrit (E := E) (s := s) (vecPair R base s hbound u) (v u)).length
      ≤ s * 2 := length_finRange_flatMap_le s 2 _ (fun _ => by simp [mSetTrit])
    _ = 2 * s := by ring

lemma mVecSet_noReads {E : Type} {R s : ℕ} (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) :
    NoReads (E := E) (mVecSet base hbound v) :=
  noReads_flatMap _ _ fun _ _ => mSetTrit_noReads _ _

lemma mVecSet_noFrees {E : Type} {R s : ℕ} (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) :
    NoFrees (E := E) (mVecSet base hbound v) :=
  noFrees_flatMap _ _ fun _ _ => mSetTrit_noFrees _ _

lemma mVecSet_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (base : ℕ) (hbound : base + 2 * s ≤ R) (v : Vec s) (st0 : Fin R → Bool) :
    holdsVec (execProg x α (mVecSet base hbound v) st0) base hbound v ∧
    ∀ r : Fin R, (r.val < base ∨ base + 2 * s ≤ r.val) →
      execProg x α (mVecSet base hbound v) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, u.val < m → holdsTrit st (vecPair R base s hbound u) (v u)) ∧
    (∀ r : Fin R, (r.val < base ∨ base + 2 * s ≤ r.val) → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s
    (fun u => mSetTrit (vecPair R base s hbound u) (v u)) P st0
    ⟨fun u hu => by omega, fun r _ => rfl⟩
    (fun i st hst => by
      have hi := mSetTrit_spec x α (vecPair R base s hbound i) (vecPair_ne R base s hbound i) (v i) st
      refine ⟨fun u hu => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; exact hi.1
        · have hd := vecPair_disj_coord R base s hbound u i hui
          have hprev := hst.1 u (by have : u.val ≠ i.val := fun h => hui (Fin.ext h); omega)
          exact ⟨by rw [hi.2 _ hd.1 hd.2.1]; exact hprev.1,
                 by rw [hi.2 _ hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have ho := vecPair_ne_of_outside R base s hbound i r hr
        rw [hi.2 r ho.1 ho.2, hst.2 r hr])
  exact ⟨fun u => hrun.1 u u.isLt, hrun.2⟩

def mVecCopy {E : Type} {R s : ℕ} (src dst : ℕ)
    (hsrc : src + 2 * s ≤ R) (hdst : dst + 2 * s ≤ R)
    (hdisj : src + 2 * s ≤ dst ∨ dst + 2 * s ≤ src) : List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u =>
    mCopyTrit (vecPair R src s hsrc u) (vecPair R dst s hdst u)
      (vecPair_disj_slot R src dst s hsrc hdst hdisj u u).1
      (vecPair_disj_slot R src dst s hsrc hdst hdisj u u).2.2.2

lemma mVecCopy_len {E : Type} {R s : ℕ} (src dst : ℕ)
    (hsrc : src + 2 * s ≤ R) (hdst : dst + 2 * s ≤ R)
    (hdisj : src + 2 * s ≤ dst ∨ dst + 2 * s ≤ src) :
    (mVecCopy (E := E) src dst hsrc hdst hdisj).length ≤ 2 * s := by
  unfold mVecCopy
  calc _ ≤ s * 2 := length_finRange_flatMap_le s 2 _ (fun _ => by simp [mCopyTrit])
    _ = 2 * s := by ring

lemma mVecCopy_noReads {E : Type} {R s : ℕ} (src dst : ℕ)
    (hsrc : src + 2 * s ≤ R) (hdst : dst + 2 * s ≤ R)
    (hdisj : src + 2 * s ≤ dst ∨ dst + 2 * s ≤ src) :
    NoReads (E := E) (mVecCopy src dst hsrc hdst hdisj) :=
  noReads_flatMap _ _ fun _ _ => mCopyTrit_noReads _ _ _ _

lemma mVecCopy_noFrees {E : Type} {R s : ℕ} (src dst : ℕ)
    (hsrc : src + 2 * s ≤ R) (hdst : dst + 2 * s ≤ R)
    (hdisj : src + 2 * s ≤ dst ∨ dst + 2 * s ≤ src) :
    NoFrees (E := E) (mVecCopy src dst hsrc hdst hdisj) :=
  noFrees_flatMap _ _ fun _ _ => mCopyTrit_noFrees _ _ _ _

lemma mVecCopy_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (src dst : ℕ) (hsrc : src + 2 * s ≤ R) (hdst : dst + 2 * s ≤ R)
    (hdisj : src + 2 * s ≤ dst ∨ dst + 2 * s ≤ src)
    (v : Vec s) (st0 : Fin R → Bool) (hv : holdsVec st0 src hsrc v) :
    holdsVec (execProg x α (mVecCopy src dst hsrc hdst hdisj) st0) dst hdst v ∧
    ∀ r : Fin R, (r.val < dst ∨ dst + 2 * s ≤ r.val) →
      execProg x α (mVecCopy src dst hsrc hdst hdisj) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, u.val < m → holdsTrit st (vecPair R dst s hdst u) (v u)) ∧
    (∀ r : Fin R, (r.val < dst ∨ dst + 2 * s ≤ r.val) → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s _ P st0
    ⟨fun u hu => by omega, fun r _ => rfl⟩
    (fun i st hst => by
      have hsrc_i : holdsTrit st (vecPair R src s hsrc i) (v i) := by
        have h1 : (vecPair R src s hsrc i).1.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).1.val := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        have h2 : (vecPair R src s hsrc i).2.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).2.val := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        exact ⟨by rw [hst.2 _ h1]; exact (hv i).1, by rw [hst.2 _ h2]; exact (hv i).2⟩
      have hi := mCopyTrit_spec x α (vecPair R src s hsrc i) (vecPair R dst s hdst i)
        (vecPair_disj_slot R src dst s hsrc hdst hdisj i i).1
        (vecPair_disj_slot R src dst s hsrc hdst hdisj i i).2.2.2
        (vecPair_ne R dst s hdst i)
        (vecPair_disj_slot R src dst s hsrc hdst hdisj i i).2.2.1
        (v i) st hsrc_i
      refine ⟨fun u hu => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; exact hi.1
        · have hd := vecPair_disj_coord R dst s hdst u i hui
          have hprev := hst.1 u (by have : u.val ≠ i.val := fun h => hui (Fin.ext h); omega)
          exact ⟨by rw [hi.2 _ hd.1 hd.2.1]; exact hprev.1,
                 by rw [hi.2 _ hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have ho := vecPair_ne_of_outside R dst s hdst i r hr
        rw [hi.2 r ho.1 ho.2, hst.2 r hr])
  exact ⟨fun u => hrun.1 u u.isLt, hrun.2⟩

def mVecAdd {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) : List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u =>
    mAddTritInto hR (vecPair R dst s hdst u) (vecPair R src s hsrc u)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)

lemma mVecAdd_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    (mVecAdd (E := E) hR dst src hdst9 hsrc9 hdst hsrc).length ≤ 48 * s := by
  unfold mVecAdd
  calc _ ≤ s * 48 := length_finRange_flatMap_le s 48 _ (fun _ => le_of_eq (mAddTritInto_len _ _ _ _ _ _ _))
    _ = 48 * s := by ring

lemma mVecAdd_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    NoReads (E := E) (mVecAdd hR dst src hdst9 hsrc9 hdst hsrc) :=
  noReads_flatMap _ _ fun _ _ => mAddTritInto_noReads _ _ _ _ _ _ _

lemma mVecAdd_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    NoFrees (E := E) (mVecAdd hR dst src hdst9 hsrc9 hdst hsrc) :=
  noFrees_flatMap _ _ fun _ _ => mAddTritInto_noFrees _ _ _ _ _ _ _

lemma mVecAdd_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (dst src : ℕ) (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R)
    (hdisj : dst + 2 * s ≤ src ∨ src + 2 * s ≤ dst)
    (a b : Vec s) (st0 : Fin R → Bool)
    (ha : holdsVec st0 dst hdst a) (hb : holdsVec st0 src hsrc b) :
    holdsVec (execProg x α (mVecAdd hR dst src hdst9 hsrc9 hdst hsrc) st0) dst hdst (vecAdd a b) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) →
      execProg x α (mVecAdd hR dst src hdst9 hsrc9 hdst hsrc) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, holdsTrit st (vecPair R dst s hdst u) (if u.val < m then a u + b u else a u)) ∧
    (∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s _ P st0
    ⟨fun u => by simpa using ha u, fun r _ => rfl⟩
    (fun i st hst => by
      have hai : holdsTrit st (vecPair R dst s hdst i) (a i) := by
        simpa using hst.1 i
      have hbi : holdsTrit st (vecPair R src s hsrc i) (b i) := by
        have h1 : 6 ≤ (vecPair R src s hsrc i).1.val ∧
            ((vecPair R src s hsrc i).1.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).1.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        have h2 : 6 ≤ (vecPair R src s hsrc i).2.val ∧
            ((vecPair R src s hsrc i).2.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).2.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        exact ⟨by rw [hst.2 _ (Or.inr h1)]; exact (hb i).1,
               by rw [hst.2 _ (Or.inr h2)]; exact (hb i).2⟩
      have hi := mAddTritInto_spec x α hR (vecPair R dst s hdst i) (vecPair R src s hsrc i)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (vecPair_ne R dst s hdst i) (a i) (b i) st hai hbi
      refine ⟨fun u => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; simpa using hi.1
        · have hd := vecPair_disj_coord R dst s hdst u i hui
          have hne_v : u.val ≠ i.val := fun h => hui (Fin.ext h)
          have hcond : (u.val < i.val + 1) ↔ (u.val < i.val) := by omega
          have hprev := hst.1 u
          simp only [hcond]
          exact ⟨by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.1 hd.2.1]; exact hprev.1,
                 by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have hr6 : r.val = 0 ∨ 6 ≤ r.val := by rcases hr with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        have hrout : r.val < dst ∨ dst + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h⟩; left; omega; exact h
        have ho := vecPair_ne_of_outside R dst s hdst i r hrout
        rw [hi.2 r hr6 ho.1 ho.2, hst.2 r hr])
  exact ⟨fun u => by unfold mVecAdd; simpa [vecAdd, u.isLt] using hrun.1 u, hrun.2⟩

def mVecSub {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) : List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u =>
    mSubTritInto hR (vecPair R dst s hdst u) (vecPair R src s hsrc u)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      (vecPair_ne R src s hsrc u)

lemma mVecSub_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    (mVecSub (E := E) hR dst src hdst9 hsrc9 hdst hsrc).length ≤ 54 * s := by
  unfold mVecSub
  calc _ ≤ s * 54 := length_finRange_flatMap_le s 54 _ (fun _ => le_of_eq (mSubTritInto_len _ _ _ _ _ _ _ _))
    _ = 54 * s := by ring

lemma mVecSub_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    NoReads (E := E) (mVecSub hR dst src hdst9 hsrc9 hdst hsrc) :=
  noReads_flatMap _ _ fun _ _ => mSubTritInto_noReads _ _ _ _ _ _ _ _

lemma mVecSub_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst src : ℕ)
    (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R) :
    NoFrees (E := E) (mVecSub hR dst src hdst9 hsrc9 hdst hsrc) :=
  noFrees_flatMap _ _ fun _ _ => mSubTritInto_noFrees _ _ _ _ _ _ _ _

lemma mVecSub_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (dst src : ℕ) (hdst9 : 9 ≤ dst) (hsrc9 : 9 ≤ src)
    (hdst : dst + 2 * s ≤ R) (hsrc : src + 2 * s ≤ R)
    (hdisj : dst + 2 * s ≤ src ∨ src + 2 * s ≤ dst)
    (a b : Vec s) (st0 : Fin R → Bool)
    (ha : holdsVec st0 dst hdst a) (hb : holdsVec st0 src hsrc b) :
    holdsVec (execProg x α (mVecSub hR dst src hdst9 hsrc9 hdst hsrc) st0) dst hdst (vecSub a b) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) →
      execProg x α (mVecSub hR dst src hdst9 hsrc9 hdst hsrc) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, holdsTrit st (vecPair R dst s hdst u) (if u.val < m then a u - b u else a u)) ∧
    (∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s _ P st0
    ⟨fun u => by simpa using ha u, fun r _ => rfl⟩
    (fun i st hst => by
      have hai : holdsTrit st (vecPair R dst s hdst i) (a i) := by simpa using hst.1 i
      have hbi : holdsTrit st (vecPair R src s hsrc i) (b i) := by
        have h1 : 6 ≤ (vecPair R src s hsrc i).1.val ∧
            ((vecPair R src s hsrc i).1.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).1.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        have h2 : 6 ≤ (vecPair R src s hsrc i).2.val ∧
            ((vecPair R src s hsrc i).2.val < dst ∨ dst + 2 * s ≤ (vecPair R src s hsrc i).2.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        exact ⟨by rw [hst.2 _ (Or.inr h1)]; exact (hb i).1,
               by rw [hst.2 _ (Or.inr h2)]; exact (hb i).2⟩
      have hi := mSubTritInto_spec x α hR (vecPair R dst s hdst i) (vecPair R src s hsrc i)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (vecPair_ne R dst s hdst i) (vecPair_ne R src s hsrc i)
        (vecPair_disj_slot R dst src s hdst hsrc hdisj i i) (a i) (b i) st hai hbi
      refine ⟨fun u => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; simpa using hi.1
        · have hd := vecPair_disj_coord R dst s hdst u i hui
          have hne_v : u.val ≠ i.val := fun h => hui (Fin.ext h)
          have hcond : (u.val < i.val + 1) ↔ (u.val < i.val) := by omega
          have hprev := hst.1 u
          simp only [hcond]
          exact ⟨by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.1 hd.2.1]; exact hprev.1,
                 by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have hr6 : r.val = 0 ∨ 6 ≤ r.val := by rcases hr with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        have hrout : r.val < dst ∨ dst + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h⟩; left; omega; exact h
        have ho := vecPair_ne_of_outside R dst s hdst i r hrout
        rw [hi.2 r hr6 ho.1 ho.2, hst.2 r hr])
  exact ⟨fun u => by unfold mVecSub; simpa [vecSub, u.isLt] using hrun.1 u, hrun.2⟩

def mVecAddScaled {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst : ℕ) (coeff : Fin R × Fin R) (bBase : ℕ)
    (hdst9 : 9 ≤ dst) (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val) (hb9 : 9 ≤ bBase)
    (hdst : dst + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) : List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u =>
    mAddScaledTritInto hR (vecPair R dst s hdst u) coeff (vecPair R bBase s hb u)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      hc1 hc2 (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)

lemma mVecAddScaled_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst : ℕ) (coeff : Fin R × Fin R) (bBase : ℕ)
    (hdst9 : 9 ≤ dst) (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val) (hb9 : 9 ≤ bBase)
    (hdst : dst + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) :
    (mVecAddScaled (E := E) hR dst coeff bBase hdst9 hc1 hc2 hb9 hdst hb).length ≤ 68 * s := by
  unfold mVecAddScaled
  calc _ ≤ s * 68 := length_finRange_flatMap_le s 68 _ (fun _ => le_of_eq (mAddScaledTritInto_len _ _ _ _ _ _ _ _ _ _))
    _ = 68 * s := by ring

lemma mVecAddScaled_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst : ℕ) (coeff : Fin R × Fin R) (bBase : ℕ)
    (hdst9 : 9 ≤ dst) (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val) (hb9 : 9 ≤ bBase)
    (hdst : dst + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) :
    NoReads (E := E) (mVecAddScaled hR dst coeff bBase hdst9 hc1 hc2 hb9 hdst hb) :=
  noReads_flatMap _ _ fun _ _ => mAddScaledTritInto_noReads _ _ _ _ _ _ _ _ _ _

lemma mVecAddScaled_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (dst : ℕ) (coeff : Fin R × Fin R) (bBase : ℕ)
    (hdst9 : 9 ≤ dst) (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val) (hb9 : 9 ≤ bBase)
    (hdst : dst + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) :
    NoFrees (E := E) (mVecAddScaled hR dst coeff bBase hdst9 hc1 hc2 hb9 hdst hb) :=
  noFrees_flatMap _ _ fun _ _ => mAddScaledTritInto_noFrees _ _ _ _ _ _ _ _ _ _

lemma mVecAddScaled_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (dst : ℕ) (coeff : Fin R × Fin R) (bBase : ℕ)
    (hdst9 : 9 ≤ dst) (hc1 : 9 ≤ coeff.1.val) (hc2 : 9 ≤ coeff.2.val) (hb9 : 9 ≤ bBase)
    (hdst : dst + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R)
    (hdisjB : dst + 2 * s ≤ bBase ∨ bBase + 2 * s ≤ dst)
    (hdisjC1 : coeff.1.val < dst ∨ dst + 2 * s ≤ coeff.1.val)
    (hdisjC2 : coeff.2.val < dst ∨ dst + 2 * s ≤ coeff.2.val)
    (a b : Vec s) (c0 : ZMod 3) (st0 : Fin R → Bool)
    (ha : holdsVec st0 dst hdst a) (hc : holdsTrit st0 coeff c0) (hbv : holdsVec st0 bBase hb b) :
    holdsVec (execProg x α (mVecAddScaled hR dst coeff bBase hdst9 hc1 hc2 hb9 hdst hb) st0) dst hdst
      (vecAdd a (vecScale c0 b)) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (9 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) →
      execProg x α (mVecAddScaled hR dst coeff bBase hdst9 hc1 hc2 hb9 hdst hb) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, holdsTrit st (vecPair R dst s hdst u) (if u.val < m then a u + c0 * b u else a u)) ∧
    (∀ r : Fin R, (r.val = 0 ∨ (9 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val))) → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s _ P st0
    ⟨fun u => by simpa using ha u, fun r _ => rfl⟩
    (fun i st hst => by
      have hai : holdsTrit st (vecPair R dst s hdst i) (a i) := by simpa using hst.1 i
      have hci : holdsTrit st coeff c0 :=
        ⟨by rw [hst.2 coeff.1 (Or.inr ⟨hc1, hdisjC1⟩)]; exact hc.1,
         by rw [hst.2 coeff.2 (Or.inr ⟨hc2, hdisjC2⟩)]; exact hc.2⟩
      have hbi : holdsTrit st (vecPair R bBase s hb i) (b i) := by
        have h1 : 9 ≤ (vecPair R bBase s hb i).1.val ∧
            ((vecPair R bBase s hb i).1.val < dst ∨ dst + 2 * s ≤ (vecPair R bBase s hb i).1.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        have h2 : 9 ≤ (vecPair R bBase s hb i).2.val ∧
            ((vecPair R bBase s hb i).2.val < dst ∨ dst + 2 * s ≤ (vecPair R bBase s hb i).2.val) := by
          have := i.isLt; dsimp only [vecPair, mkPair]; omega
        exact ⟨by rw [hst.2 _ (Or.inr h1)]; exact (hbv i).1,
               by rw [hst.2 _ (Or.inr h2)]; exact (hbv i).2⟩
      have hi := mAddScaledTritInto_spec x α hR (vecPair R dst s hdst i) coeff (vecPair R bBase s hb i)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (vecPair_ne R dst s hdst i) hc1 hc2
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
        (a i) c0 (b i) st hai hci hbi
      refine ⟨fun u => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; simpa using hi.1
        · have hd := vecPair_disj_coord R dst s hdst u i hui
          have hne_v : u.val ≠ i.val := fun h => hui (Fin.ext h)
          have hcond : (u.val < i.val + 1) ↔ (u.val < i.val) := by omega
          have hprev := hst.1 u
          simp only [hcond]
          exact ⟨by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.1 hd.2.1]; exact hprev.1,
                 by rw [hi.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have hr9 : r.val = 0 ∨ 9 ≤ r.val := by rcases hr with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        have hrout : r.val < dst ∨ dst + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h⟩; left; omega; exact h
        have ho := vecPair_ne_of_outside R dst s hdst i r hrout
        rw [hi.2 r hr9 ho.1 ho.2, hst.2 r hr])
  exact ⟨fun u => by unfold mVecAddScaled; simpa [vecAdd, vecScale, u.isLt] using hrun.1 u, hrun.2⟩

def mVecMulThetaStep {E : Type} {R s : ℕ} (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base)
    (hbase : base + 2 * s ≤ R) (topPair : Fin R × Fin R)
    (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val) (htne : topPair.1 ≠ topPair.2)
    (c : Vec s) (u : Fin s) : List (RegInstr E R s) :=
  if c u = 0 then []
  else if c u = 1 then
    mAddTritInto hR (vecPair R base s hbase u) topPair
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      (by omega) (by omega)
  else
    mSubTritInto hR (vecPair R base s hbase u) topPair
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      (by omega) (by omega) htne

def mVecMulTheta {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < base ∨ base + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < base ∨ base + 2 * s ≤ topPair.2.val) : List (RegInstr E R s) :=
  mCopyTrit (vecPair R base s hbase ⟨s - 1, by omega⟩) topPair
    (by have := (vecPair_ne_of_outside R base s hbase ⟨s - 1, by omega⟩ topPair.1 htdisj1).1; exact this.symm)
    (by have := (vecPair_ne_of_outside R base s hbase ⟨s - 1, by omega⟩ topPair.2 htdisj2).2; exact this.symm) ++
  ((List.finRange (s - 1)).flatMap fun j =>
    let idx : Fin s := ⟨s - 1 - j.val, by omega⟩
    let prev : Fin s := ⟨s - 2 - j.val, by have := j.isLt; omega⟩
    have hne : prev ≠ idx := fun h => by
      have := congrArg Fin.val h; dsimp only [idx, prev] at this; have := j.isLt; omega
    mCopyTrit (vecPair R base s hbase prev) (vecPair R base s hbase idx)
      (vecPair_disj_coord R base s hbase prev idx hne).1
      (vecPair_disj_coord R base s hbase prev idx hne).2.2.2) ++
  mSetTrit (vecPair R base s hbase ⟨0, hs⟩) 0 ++
  ((List.finRange s).flatMap fun u => mVecMulThetaStep hR base hbase9 hbase topPair ht1 ht2 htne c u)

lemma mVecMulTheta_len {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < base ∨ base + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < base ∨ base + 2 * s ≤ topPair.2.val) :
    (mVecMulTheta (E := E) hs c hR base hbase9 hbase topPair ht1 ht2 htne htdisj1 htdisj2).length ≤ 56 * s + 2 := by
  unfold mVecMulTheta
  simp only [List.length_append]
  have h1 : (mCopyTrit (E := E) (s := s) (vecPair R base s hbase ⟨s - 1, by omega⟩) topPair
      (vecPair_ne_of_outside R base s hbase ⟨s - 1, by omega⟩ topPair.1 htdisj1).1.symm
      (vecPair_ne_of_outside R base s hbase ⟨s - 1, by omega⟩ topPair.2 htdisj2).2.symm).length ≤ 2 := by
    simp [mCopyTrit]
  have h3 : (mSetTrit (E := E) (s := s) (vecPair R base s hbase ⟨0, hs⟩) 0).length ≤ 2 := by
    simp [mSetTrit]
  have h4 : ((List.finRange s).flatMap fun u =>
      mVecMulThetaStep (E := E) hR base hbase9 hbase topPair ht1 ht2 htne c u).length ≤ s * 54 := by
    refine length_finRange_flatMap_le s 54 _ fun u => ?_
    unfold mVecMulThetaStep
    split_ifs
    · simp
    · rw [mAddTritInto_len]; omega
    · rw [mSubTritInto_len]
  have h2 : ((List.finRange (s - 1)).flatMap fun j =>
      let idx : Fin s := ⟨s - 1 - j.val, by omega⟩
      let prev : Fin s := ⟨s - 2 - j.val, by have := j.isLt; omega⟩
      have hne : prev ≠ idx := fun h => by
        have := congrArg Fin.val h; dsimp only [idx, prev] at this; have := j.isLt; omega
      mCopyTrit (E := E) (s := s) (vecPair R base s hbase prev) (vecPair R base s hbase idx)
        (vecPair_disj_coord R base s hbase prev idx hne).1
        (vecPair_disj_coord R base s hbase prev idx hne).2.2.2).length ≤ (s - 1) * 2 :=
    length_finRange_flatMap_le (s - 1) 2 _ (fun _ => by dsimp only; simp [mCopyTrit])
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) (by omega)

lemma mVecMulTheta_noReads {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < base ∨ base + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < base ∨ base + 2 * s ≤ topPair.2.val) :
    NoReads (E := E) (mVecMulTheta hs c hR base hbase9 hbase topPair ht1 ht2 htne htdisj1 htdisj2) := by
  unfold mVecMulTheta
  refine noReads_append _ _ (noReads_append _ _ (noReads_append _ _
    (mCopyTrit_noReads _ _ _ _)
    (noReads_flatMap _ _ fun _ _ => mCopyTrit_noReads _ _ _ _))
    (mSetTrit_noReads _ _))
    (noReads_flatMap _ _ fun u _ => ?_)
  unfold mVecMulThetaStep
  split_ifs
  · exact noReads_nil
  · exact mAddTritInto_noReads _ _ _ _ _ _ _
  · exact mSubTritInto_noReads _ _ _ _ _ _ _ _

lemma mVecMulTheta_noFrees {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < base ∨ base + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < base ∨ base + 2 * s ≤ topPair.2.val) :
    NoFrees (E := E) (mVecMulTheta hs c hR base hbase9 hbase topPair ht1 ht2 htne htdisj1 htdisj2) := by
  unfold mVecMulTheta
  refine noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
    (mCopyTrit_noFrees _ _ _ _)
    (noFrees_flatMap _ _ fun _ _ => mCopyTrit_noFrees _ _ _ _))
    (mSetTrit_noFrees _ _))
    (noFrees_flatMap _ _ fun u _ => ?_)
  unfold mVecMulThetaStep
  split_ifs
  · exact noFrees_nil
  · exact mAddTritInto_noFrees _ _ _ _ _ _ _
  · exact mSubTritInto_noFrees _ _ _ _ _ _ _ _

lemma zmod3_add_mul_eq (u t c : ZMod 3) :
    (if c = 0 then u else if c = 1 then u + t else u - t) = u + t * c := by
  fin_cases u <;> fin_cases t <;> fin_cases c <;> decide

lemma mVecMulTheta_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < base ∨ base + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < base ∨ base + 2 * s ≤ topPair.2.val)
    (a : Vec s) (st0 : Fin R → Bool) (ha : holdsVec st0 base hbase a) :
    holdsVec (execProg x α (mVecMulTheta hs c hR base hbase9 hbase topPair ht1 ht2 htne htdisj1 htdisj2) st0)
      base hbase (vecMulTheta hs c a) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < base ∨ base + 2 * s ≤ r.val))) →
      r ≠ topPair.1 → r ≠ topPair.2 →
      execProg x α (mVecMulTheta hs c hR base hbase9 hbase topPair ht1 ht2 htne htdisj1 htdisj2) st0 r = st0 r := by
  unfold mVecMulTheta
  simp only [execProg_append]
  let lastIdx : Fin s := ⟨s - 1, by omega⟩
  set st1 := execProg x α (mCopyTrit (vecPair R base s hbase lastIdx) topPair _ _) st0
  have hcopy := mCopyTrit_spec x α (vecPair R base s hbase lastIdx) topPair
    (vecPair_ne_of_outside R base s hbase lastIdx topPair.1 htdisj1).1.symm
    (vecPair_ne_of_outside R base s hbase lastIdx topPair.2 htdisj2).2.symm
    htne
    (vecPair_ne_of_outside R base s hbase lastIdx topPair.1 htdisj1).2.symm
    (a lastIdx) st0 (ha lastIdx)
  have hst1_top : holdsTrit st1 topPair (a lastIdx) := hcopy.1
  have hst1_base : holdsVec st1 base hbase a := fun u =>
    ⟨by dsimp only [st1]; rw [hcopy.2 _ (vecPair_ne_of_outside R base s hbase u topPair.1 htdisj1).1.symm
          (vecPair_ne_of_outside R base s hbase u topPair.2 htdisj2).1.symm]; exact (ha u).1,
     by dsimp only [st1]; rw [hcopy.2 _ (vecPair_ne_of_outside R base s hbase u topPair.1 htdisj1).2.symm
          (vecPair_ne_of_outside R base s hbase u topPair.2 htdisj2).2.symm]; exact (ha u).2⟩
  have hst1_pres : ∀ r : Fin R, r ≠ topPair.1 → r ≠ topPair.2 → st1 r = st0 r := hcopy.2
  let Pshift : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, holdsTrit st (vecPair R base s hbase u)
      (if h : s - 1 - m < u.val then a ⟨u.val - 1, by omega⟩ else a u)) ∧
    (∀ r : Fin R, (r.val < base ∨ base + 2 * s ≤ r.val) → st r = st1 r)
  set st2 := execProg x α ((List.finRange (s - 1)).flatMap fun j =>
    let idx : Fin s := ⟨s - 1 - j.val, by omega⟩
    let prev : Fin s := ⟨s - 2 - j.val, by have := j.isLt; omega⟩
    have hne : prev ≠ idx := fun h => by
      have := congrArg Fin.val h; dsimp only [idx, prev] at this; have := j.isLt; omega
    mCopyTrit (vecPair R base s hbase prev) (vecPair R base s hbase idx)
      (vecPair_disj_coord R base s hbase prev idx hne).1
      (vecPair_disj_coord R base s hbase prev idx hne).2.2.2) st1
  have hshift : Pshift (s - 1) st2 := by
    refine execProg_finRange_flatMap x α (s - 1) _ Pshift st1
      ⟨fun u => by
        have hu : ¬ s - 1 - 0 < u.val := by have := u.isLt; omega
        simp only [hu, ↓reduceDIte]
        exact hst1_base u,
       fun r _ => rfl⟩
      (fun j st hst => by
        let idx : Fin s := ⟨s - 1 - j.val, by omega⟩
        let prev : Fin s := ⟨s - 2 - j.val, by have := j.isLt; omega⟩
        have hne : prev ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp only [idx, prev] at this; have := j.isLt; omega
        have hprev_holds : holdsTrit st (vecPair R base s hbase prev) (a prev) := by
          have hp := hst.1 prev
          have hnot : ¬ s - 1 - j.val < prev.val := by dsimp only [prev]; have := j.isLt; omega
          simpa [hnot] using hp
        have hj := mCopyTrit_spec x α (vecPair R base s hbase prev) (vecPair R base s hbase idx)
          (vecPair_disj_coord R base s hbase prev idx hne).1
          (vecPair_disj_coord R base s hbase prev idx hne).2.2.2
          (vecPair_ne R base s hbase idx)
          (vecPair_disj_coord R base s hbase prev idx hne).2.2.1
          (a prev) st hprev_holds
        refine ⟨fun u => ?_, fun r hr => ?_⟩
        · by_cases hui : u = idx
          · subst hui
            have hcond : s - 1 - (j.val + 1) < idx.val := by dsimp only [idx]; have := j.isLt; omega
            have heq : (⟨idx.val - 1, by omega⟩ : Fin s) = prev := by
              apply Fin.ext; dsimp only [idx, prev]; have := j.isLt; omega
            simp only [hcond, ↓reduceDIte, heq]
            exact hj.1
          · have hd := vecPair_disj_coord R base s hbase u idx hui
            have hne_v : u.val ≠ s - 1 - j.val := fun h => hui (Fin.ext h)
            have hcond : (s - 1 - (j.val + 1) < u.val) ↔ (s - 1 - j.val < u.val) := by
              have := j.isLt; omega
            have hpu := hst.1 u
            by_cases hc' : s - 1 - j.val < u.val
            · have hc2 : s - 1 - (j.val + 1) < u.val := hcond.mpr hc'
              simp only [hc2, ↓reduceDIte]
              simp only [hc', ↓reduceDIte] at hpu
              exact ⟨by rw [hj.2 _ hd.1 hd.2.1]; exact hpu.1,
                     by rw [hj.2 _ hd.2.2.1 hd.2.2.2]; exact hpu.2⟩
            · have hc2 : ¬ s - 1 - (j.val + 1) < u.val := fun h => hc' (hcond.mp h)
              simp only [hc2, ↓reduceDIte]
              simp only [hc', ↓reduceDIte] at hpu
              exact ⟨by rw [hj.2 _ hd.1 hd.2.1]; exact hpu.1,
                     by rw [hj.2 _ hd.2.2.1 hd.2.2.2]; exact hpu.2⟩
        · have ho := vecPair_ne_of_outside R base s hbase idx r hr
          rw [hj.2 r ho.1 ho.2, hst.2 r hr])
  set st3 := execProg x α (mSetTrit (vecPair R base s hbase ⟨0, hs⟩) 0) st2
  have hset0 := mSetTrit_spec x α (vecPair R base s hbase ⟨0, hs⟩) (vecPair_ne R base s hbase ⟨0, hs⟩) 0 st2
  let shifted : Vec s := fun u => if h : 0 < u.val then a ⟨u.val - 1, by omega⟩ else 0
  have hst3_base : holdsVec st3 base hbase shifted := fun u => by
    by_cases hu0 : u = ⟨0, hs⟩
    · subst hu0; simpa [shifted] using hset0.1
    · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu0 (Fin.ext h))
      have hd := vecPair_disj_coord R base s hbase u ⟨0, hs⟩ hu0
      have hpu := hshift.1 u
      have hcond : s - 1 - (s - 1) < u.val := by omega
      simp only [hcond, ↓reduceDIte] at hpu
      simp only [shifted, hu_pos, ↓reduceDIte]
      exact ⟨by dsimp only [st3]; rw [hset0.2 _ hd.1 hd.2.1]; exact hpu.1,
             by dsimp only [st3]; rw [hset0.2 _ hd.2.2.1 hd.2.2.2]; exact hpu.2⟩
  have hst3_out : ∀ r : Fin R, (r.val < base ∨ base + 2 * s ≤ r.val) → st3 r = st1 r := fun r hr => by
    have ho := vecPair_ne_of_outside R base s hbase ⟨0, hs⟩ r hr
    dsimp only [st3]; rw [hset0.2 r ho.1 ho.2, hshift.2 r hr]
  have hst3_top : holdsTrit st3 topPair (a lastIdx) :=
    ⟨by rw [hst3_out topPair.1 htdisj1]; exact hst1_top.1,
     by rw [hst3_out topPair.2 htdisj2]; exact hst1_top.2⟩
  let Padd : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (∀ u : Fin s, holdsTrit st (vecPair R base s hbase u)
      (if u.val < m then shifted u + a lastIdx * c u else shifted u)) ∧
    (∀ r : Fin R, (r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < base ∨ base + 2 * s ≤ r.val))) → st r = st3 r)
  have hadd := execProg_finRange_flatMap x α s _ Padd st3
    ⟨fun u => by simpa using hst3_base u, fun r _ => rfl⟩
    (fun i st hst => by
      have hsi : holdsTrit st (vecPair R base s hbase i) (shifted i) := by simpa using hst.1 i
      have hti : holdsTrit st topPair (a lastIdx) :=
        ⟨by rw [hst.2 topPair.1 (Or.inr ⟨by omega, htdisj1⟩)]; exact hst3_top.1,
         by rw [hst.2 topPair.2 (Or.inr ⟨by omega, htdisj2⟩)]; exact hst3_top.2⟩
      have hstep_res : holdsTrit (execProg x α (mVecMulThetaStep hR base hbase9 hbase topPair ht1 ht2 htne c i) st)
            (vecPair R base s hbase i) (shifted i + a lastIdx * c i) ∧
          ∀ r : Fin R, (r.val = 0 ∨ 6 ≤ r.val) →
            r ≠ (vecPair R base s hbase i).1 → r ≠ (vecPair R base s hbase i).2 →
            execProg x α (mVecMulThetaStep hR base hbase9 hbase topPair ht1 ht2 htne c i) st r = st r := by
        unfold mVecMulThetaStep
        split_ifs with hc0 hc1
        · rw [hc0]
          exact ⟨by simpa [execProg] using hsi, fun r _ _ _ => rfl⟩
        · have heq : shifted i + a lastIdx * c i = shifted i + a lastIdx := by rw [hc1, mul_one]
          rw [heq]
          exact mAddTritInto_spec x α hR (vecPair R base s hbase i) topPair
            (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
            (by omega) (by omega) (vecPair_ne R base s hbase i) (shifted i) (a lastIdx) st hsi hti
        · have hc2 : c i = 2 := by
            revert hc0 hc1
            generalize c i = z
            intro hc0 hc1
            fin_cases z
            · exact absurd rfl hc0
            · exact absurd rfl hc1
            · rfl
          have heq : shifted i + a lastIdx * c i = shifted i - a lastIdx := by
            rw [hc2]
            generalize shifted i = u; generalize a lastIdx = t
            fin_cases u <;> fin_cases t <;> decide
          rw [heq]
          have hd1 := vecPair_ne_of_outside R base s hbase i topPair.1 htdisj1
          have hd2 := vecPair_ne_of_outside R base s hbase i topPair.2 htdisj2
          exact mSubTritInto_spec x α hR (vecPair R base s hbase i) topPair
            (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
            (by omega) (by omega) (vecPair_ne R base s hbase i) htne
            ⟨hd1.1.symm, hd2.1.symm, hd1.2.symm, hd2.2.symm⟩ (shifted i) (a lastIdx) st hsi hti
      refine ⟨fun u => ?_, fun r hr => ?_⟩
      · by_cases hui : u = i
        · subst hui; simpa using hstep_res.1
        · have hd := vecPair_disj_coord R base s hbase u i hui
          have hne_v : u.val ≠ i.val := fun h => hui (Fin.ext h)
          have hcond : (u.val < i.val + 1) ↔ (u.val < i.val) := by omega
          have hprev := hst.1 u
          simp only [hcond]
          exact ⟨by rw [hstep_res.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.1 hd.2.1]; exact hprev.1,
                 by rw [hstep_res.2 _ (Or.inr (by dsimp only [vecPair, mkPair]; omega)) hd.2.2.1 hd.2.2.2]; exact hprev.2⟩
      · have hr6 : r.val = 0 ∨ 6 ≤ r.val := by rcases hr with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        have hrout : r.val < base ∨ base + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h⟩; left; omega; exact h
        have ho := vecPair_ne_of_outside R base s hbase i r hrout
        rw [hstep_res.2 r hr6 ho.1 ho.2, hst.2 r hr])
  refine ⟨fun u => by simpa [vecMulTheta, shifted, lastIdx, u.isLt] using hadd.1 u,
    fun r hr hrt1 hrt2 => ?_⟩
  have hrout : r.val < base ∨ base + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h⟩; left; omega; exact h
  rw [hadd.2 r hr, hst3_out r hrout, hst1_pres r hrt1 hrt2]

def mVecMulLoop {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (aBase bBase accBase : ℕ) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) :
    ℕ → List (RegInstr E R s)
  | 0 => []
  | k + 1 =>
    let idx : Fin s := ⟨min k (s - 1), by omega⟩
    mVecMulTheta hs c hR accBase hacc9 hacc topPair ht1 ht2 htne htdisj1 htdisj2 ++
    mVecAddScaled hR accBase (vecPair R aBase s ha idx) bBase hacc9
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)
      hb9 hacc hb ++
    mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisj1 htdisj2 k

lemma mVecMulLoop_len {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (aBase bBase accBase : ℕ) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) (k : ℕ) :
    (mVecMulLoop (E := E) hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisj1 htdisj2 k).length ≤
      k * (124 * s + 2) := by
  induction k with
  | zero => simp [mVecMulLoop]
  | succ k ih =>
    unfold mVecMulLoop
    simp only [List.length_append]
    have h1 := mVecMulTheta_len (E := E) hs c hR accBase hacc9 hacc topPair ht1 ht2 htne htdisj1 htdisj2
    have h2 := mVecAddScaled_len (E := E) hR accBase (vecPair R aBase s ha ⟨min k (s - 1), by omega⟩)
      bBase hacc9 (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega) hb9 hacc hb
    calc _ ≤ (56 * s + 2) + 68 * s + k * (124 * s + 2) := by omega
      _ = (k + 1) * (124 * s + 2) := by ring

lemma mVecMulLoop_noReads {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (aBase bBase accBase : ℕ) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) (k : ℕ) :
    NoReads (E := E) (mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisj1 htdisj2 k) := by
  induction k with
  | zero => exact noReads_nil
  | succ k ih =>
    unfold mVecMulLoop
    exact noReads_append _ _ (noReads_append _ _ (mVecMulTheta_noReads _ _ _ _ _ _ _ _ _ _ _ _)
      (mVecAddScaled_noReads _ _ _ _ _ _ _ _ _ _)) ih

lemma mVecMulLoop_noFrees {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (aBase bBase accBase : ℕ) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisj1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisj2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) (k : ℕ) :
    NoFrees (E := E) (mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisj1 htdisj2 k) := by
  induction k with
  | zero => exact noFrees_nil
  | succ k ih =>
    unfold mVecMulLoop
    exact noFrees_append _ _ (noFrees_append _ _ (mVecMulTheta_noFrees _ _ _ _ _ _ _ _ _ _ _ _)
      (mVecAddScaled_noFrees _ _ _ _ _ _ _ _ _ _)) ih

lemma mVecMulLoop_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (aBase bBase accBase : ℕ) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjA : accBase + 2 * s ≤ aBase ∨ aBase + 2 * s ≤ accBase)
    (hdisjB : accBase + 2 * s ≤ bBase ∨ bBase + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val)
    (htdisjA1 : topPair.1.val < aBase ∨ aBase + 2 * s ≤ topPair.1.val)
    (htdisjA2 : topPair.2.val < aBase ∨ aBase + 2 * s ≤ topPair.2.val)
    (htdisjB1 : topPair.1.val < bBase ∨ bBase + 2 * s ≤ topPair.1.val)
    (htdisjB2 : topPair.2.val < bBase ∨ bBase + 2 * s ≤ topPair.2.val)
    (a b : Vec s) (k : ℕ) (acc : Vec s) (st0 : Fin R → Bool)
    (hav : holdsVec st0 aBase ha a) (hbv : holdsVec st0 bBase hb b) (haccv : holdsVec st0 accBase hacc acc) :
    holdsVec (execProg x α (mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 k) st0)
      accBase hacc (vecMulLoop hs c a b k acc) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (9 ≤ r.val ∧ (r.val < accBase ∨ accBase + 2 * s ≤ r.val))) →
      r ≠ topPair.1 → r ≠ topPair.2 →
      execProg x α (mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 k) st0 r = st0 r := by
  induction k generalizing acc st0 with
  | zero => exact ⟨haccv, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    unfold mVecMulLoop vecMulLoop
    simp only [execProg_append]
    let idx : Fin s := ⟨min k (s - 1), by omega⟩
    set st1 := execProg x α (mVecMulTheta hs c hR accBase hacc9 hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2) st0
    have h1 := mVecMulTheta_spec x α hs c hR accBase hacc9 hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 acc st0 haccv
    have hst1_a : holdsVec st1 aBase ha a := fun u => by
      have hu := u.isLt
      have hne1 := vecPair_ne_of_outside R aBase s ha u topPair.1 htdisjA1
      have hne2 := vecPair_ne_of_outside R aBase s ha u topPair.2 htdisjA2
      exact ⟨by dsimp only [st1]; rw [h1.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩) hne1.1.symm hne2.1.symm]; exact (hav u).1,
             by dsimp only [st1]; rw [h1.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩) hne1.2.symm hne2.2.symm]; exact (hav u).2⟩
    have hst1_b : holdsVec st1 bBase hb b := fun u => by
      have hu := u.isLt
      have hne1 := vecPair_ne_of_outside R bBase s hb u topPair.1 htdisjB1
      have hne2 := vecPair_ne_of_outside R bBase s hb u topPair.2 htdisjB2
      exact ⟨by dsimp only [st1]; rw [h1.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩) hne1.1.symm hne2.1.symm]; exact (hbv u).1,
             by dsimp only [st1]; rw [h1.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩) hne1.2.symm hne2.2.symm]; exact (hbv u).2⟩
    set st2 := execProg x α (mVecAddScaled hR accBase (vecPair R aBase s ha idx) bBase hacc9
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega) hb9 hacc hb) st1
    have h2 := mVecAddScaled_spec x α hR accBase (vecPair R aBase s ha idx) bBase hacc9
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega) hb9 hacc hb
      hdisjB (by have := idx.isLt; dsimp only [vecPair, mkPair]; omega)
      (by have := idx.isLt; dsimp only [vecPair, mkPair]; omega)
      (vecMulTheta hs c acc) b (a idx) st1 h1.1 (hst1_a idx) hst1_b
    have hst2_a : holdsVec st2 aBase ha a := fun u => by
      have hu := u.isLt
      exact ⟨by dsimp only [st2]; rw [h2.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩)]; exact (hst1_a u).1,
             by dsimp only [st2]; rw [h2.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩)]; exact (hst1_a u).2⟩
    have hst2_b : holdsVec st2 bBase hb b := fun u => by
      have hu := u.isLt
      exact ⟨by dsimp only [st2]; rw [h2.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩)]; exact (hst1_b u).1,
             by dsimp only [st2]; rw [h2.2 _ (Or.inr ⟨by dsimp only [vecPair, mkPair]; omega, by dsimp only [vecPair, mkPair]; omega⟩)]; exact (hst1_b u).2⟩
    have h3 := ih (vecAdd (vecMulTheta hs c acc) (vecScale (a idx) b)) st2 hst2_a hst2_b h2.1
    refine ⟨h3.1, fun r hr hrt1 hrt2 => ?_⟩
    rw [h3.2 r hr hrt1 hrt2]
    dsimp only [st2]
    rw [h2.2 r hr]
    dsimp only [st1]
    have hr6 : r.val = 0 ∨ (6 ≤ r.val ∧ (r.val < accBase ∨ accBase + 2 * s ≤ r.val)) := by
      rcases hr with h | ⟨h1', h2'⟩; exact Or.inl h; exact Or.inr ⟨by omega, h2'⟩
    exact h1.2 r hr6 hrt1 hrt2

def mVecMul {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (dst aBase bBase accBase : ℕ) (_hdst9 : 9 ≤ dst) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (hdst : dst + 2 * s ≤ R) (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjDst : accBase + 2 * s ≤ dst ∨ dst + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) :
    List (RegInstr E R s) :=
  mVecSet accBase hacc vecZero ++
  mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 s ++
  mVecCopy accBase dst hacc hdst hdisjDst

lemma mVecMul_len {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (dst aBase bBase accBase : ℕ) (hdst9 : 9 ≤ dst) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (hdst : dst + 2 * s ≤ R) (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjDst : accBase + 2 * s ≤ dst ∨ dst + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) :
    (mVecMul (E := E) hs c hR dst aBase bBase accBase hdst9 ha9 hb9 hacc9 hdst ha hb hacc hdisjDst topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2).length ≤
      130 * s * s := by
  unfold mVecMul
  simp only [List.length_append]
  have h1 := mVecSet_len (E := E) accBase hacc vecZero
  have h2 := mVecMulLoop_len (E := E) hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 s
  have h3 := mVecCopy_len (E := E) accBase dst hacc hdst hdisjDst
  have hsq : s ≤ s * s := Nat.le_mul_self s
  calc _ ≤ 2 * s + s * (124 * s + 2) + 2 * s := by omega
    _ = 124 * (s * s) + 6 * s := by ring
    _ ≤ 124 * (s * s) + 6 * (s * s) := by omega
    _ = 130 * s * s := by ring

lemma mVecMul_noReads {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (dst aBase bBase accBase : ℕ) (hdst9 : 9 ≤ dst) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (hdst : dst + 2 * s ≤ R) (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjDst : accBase + 2 * s ≤ dst ∨ dst + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) :
    NoReads (E := E) (mVecMul hs c hR dst aBase bBase accBase hdst9 ha9 hb9 hacc9 hdst ha hb hacc hdisjDst topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2) :=
  noReads_append _ _ (noReads_append _ _ (mVecSet_noReads _ _ _)
    (mVecMulLoop_noReads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) (mVecCopy_noReads _ _ _ _ _)

lemma mVecMul_noFrees {E : Type} {R s : ℕ} (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (dst aBase bBase accBase : ℕ) (hdst9 : 9 ≤ dst) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (hdst : dst + 2 * s ≤ R) (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjDst : accBase + 2 * s ≤ dst ∨ dst + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val) :
    NoFrees (E := E) (mVecMul hs c hR dst aBase bBase accBase hdst9 ha9 hb9 hacc9 hdst ha hb hacc hdisjDst topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2) :=
  noFrees_append _ _ (noFrees_append _ _ (mVecSet_noFrees _ _ _)
    (mVecMulLoop_noFrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) (mVecCopy_noFrees _ _ _ _ _)

lemma mVecMul_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hs : 0 < s) (c : Vec s) (hR : 9 ≤ R)
    (dst aBase bBase accBase : ℕ) (hdst9 : 9 ≤ dst) (ha9 : 9 ≤ aBase) (hb9 : 9 ≤ bBase) (hacc9 : 9 ≤ accBase)
    (hdst : dst + 2 * s ≤ R) (ha : aBase + 2 * s ≤ R) (hb : bBase + 2 * s ≤ R) (hacc : accBase + 2 * s ≤ R)
    (hdisjDst : accBase + 2 * s ≤ dst ∨ dst + 2 * s ≤ accBase)
    (hdisjA : accBase + 2 * s ≤ aBase ∨ aBase + 2 * s ≤ accBase)
    (hdisjB : accBase + 2 * s ≤ bBase ∨ bBase + 2 * s ≤ accBase)
    (topPair : Fin R × Fin R) (ht1 : 9 ≤ topPair.1.val) (ht2 : 9 ≤ topPair.2.val)
    (htne : topPair.1 ≠ topPair.2)
    (htdisjAcc1 : topPair.1.val < accBase ∨ accBase + 2 * s ≤ topPair.1.val)
    (htdisjAcc2 : topPair.2.val < accBase ∨ accBase + 2 * s ≤ topPair.2.val)
    (htdisjA1 : topPair.1.val < aBase ∨ aBase + 2 * s ≤ topPair.1.val)
    (htdisjA2 : topPair.2.val < aBase ∨ aBase + 2 * s ≤ topPair.2.val)
    (htdisjB1 : topPair.1.val < bBase ∨ bBase + 2 * s ≤ topPair.1.val)
    (htdisjB2 : topPair.2.val < bBase ∨ bBase + 2 * s ≤ topPair.2.val)
    (a b : Vec s) (st0 : Fin R → Bool)
    (hav : holdsVec st0 aBase ha a) (hbv : holdsVec st0 bBase hb b) :
    holdsVec (execProg x α (mVecMul hs c hR dst aBase bBase accBase hdst9 ha9 hb9 hacc9 hdst ha hb hacc hdisjDst topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2) st0)
      dst hdst (vecMul hs c a b) ∧
    ∀ r : Fin R, (r.val = 0 ∨ (9 ≤ r.val ∧ (r.val < dst ∨ dst + 2 * s ≤ r.val) ∧ (r.val < accBase ∨ accBase + 2 * s ≤ r.val))) →
      r ≠ topPair.1 → r ≠ topPair.2 →
      execProg x α (mVecMul hs c hR dst aBase bBase accBase hdst9 ha9 hb9 hacc9 hdst ha hb hacc hdisjDst topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2) st0 r = st0 r := by
  unfold mVecMul vecMul
  simp only [execProg_append]
  set st1 := execProg x α (mVecSet accBase hacc vecZero) st0
  have h1 := mVecSet_spec x α accBase hacc vecZero st0
  have hst1_a : holdsVec st1 aBase ha a := fun u => by
    have hu := u.isLt
    exact ⟨by dsimp only [st1]; rw [h1.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hav u).1,
           by dsimp only [st1]; rw [h1.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hav u).2⟩
  have hst1_b : holdsVec st1 bBase hb b := fun u => by
    have hu := u.isLt
    exact ⟨by dsimp only [st1]; rw [h1.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hbv u).1,
           by dsimp only [st1]; rw [h1.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hbv u).2⟩
  set st2 := execProg x α (mVecMulLoop hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 s) st1
  have h2 := mVecMulLoop_spec x α hs c hR aBase bBase accBase ha9 hb9 hacc9 ha hb hacc
    hdisjA hdisjB topPair ht1 ht2 htne htdisjAcc1 htdisjAcc2 htdisjA1 htdisjA2 htdisjB1 htdisjB2
    a b s vecZero st1 hst1_a hst1_b h1.1
  have h3 := mVecCopy_spec x α accBase dst hacc hdst hdisjDst (vecMulLoop hs c a b s vecZero) st2 h2.1
  refine ⟨h3.1, fun r hr hrt1 hrt2 => ?_⟩
  have hrd : r.val < dst ∨ dst + 2 * s ≤ r.val := by rcases hr with h | ⟨_, h, _⟩; left; omega; exact h
  have hra : r.val < accBase ∨ accBase + 2 * s ≤ r.val := by rcases hr with h | ⟨_, _, h⟩; left; omega; exact h
  have hr2 : r.val = 0 ∨ (9 ≤ r.val ∧ (r.val < accBase ∨ accBase + 2 * s ≤ r.val)) := by
    rcases hr with h | ⟨h9, _, h⟩; exact Or.inl h; exact Or.inr ⟨h9, h⟩
  rw [h3.2 r hrd]
  dsimp only [st2]
  rw [h2.2 r hr2 hrt1 hrt2]
  dsimp only [st1]
  exact h1.2 r hra

def mVecCheckZero {E : Type} {R s : ℕ} (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base)
    (hbase : base + 2 * s ≤ R) : List (RegInstr E R s) :=
  (List.finRange s).flatMap fun u =>
    mCheckTritZero hR (vecPair R base s hbase u)
      (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)

lemma mVecCheckZero_len {E : Type} {R s : ℕ} (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base)
    (hbase : base + 2 * s ≤ R) :
    (mVecCheckZero (E := E) hR base hbase9 hbase).length ≤ 8 * s := by
  unfold mVecCheckZero
  calc _ ≤ s * 8 := length_finRange_flatMap_le s 8 _ (fun _ => le_of_eq (mCheckTritZero_len _ _ _ _))
    _ = 8 * s := by ring

lemma mVecCheckZero_noReads {E : Type} {R s : ℕ} (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base)
    (hbase : base + 2 * s ≤ R) :
    NoReads (E := E) (mVecCheckZero hR base hbase9 hbase) :=
  noReads_flatMap _ _ fun _ _ => mCheckTritZero_noReads _ _ _ _

lemma mVecCheckZero_noFrees {E : Type} {R s : ℕ} (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base)
    (hbase : base + 2 * s ≤ R) :
    NoFrees (E := E) (mVecCheckZero hR base hbase9 hbase) :=
  noFrees_flatMap _ _ fun _ _ => mCheckTritZero_noFrees _ _ _ _

lemma mVecCheckZero_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (hR : 9 ≤ R) (base : ℕ) (hbase9 : 9 ≤ base) (hbase : base + 2 * s ≤ R)
    (v : Vec s) (st0 : Fin R → Bool) (hv : holdsVec st0 base hbase v) :
    (execProg x α (mVecCheckZero hR base hbase9 hbase) st0 ⟨0, by omega⟩ = true ↔
      (st0 ⟨0, by omega⟩ = true ∧ v = vecZero)) ∧
    ∀ r : Fin R, 6 ≤ r.val → execProg x α (mVecCheckZero hR base hbase9 hbase) st0 r = st0 r := by
  let P : ℕ → (Fin R → Bool) → Prop := fun m st =>
    (st ⟨0, by omega⟩ = true ↔ st0 ⟨0, by omega⟩ = true ∧ ∀ u : Fin s, u.val < m → v u = 0) ∧
    (∀ r : Fin R, 6 ≤ r.val → st r = st0 r)
  have hrun := execProg_finRange_flatMap x α s _ P st0
    ⟨by simp, fun r _ => rfl⟩
    (fun i st hst => by
      have hvi : holdsTrit st (vecPair R base s hbase i) (v i) :=
        ⟨by rw [hst.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hv i).1,
         by rw [hst.2 _ (by dsimp only [vecPair, mkPair]; omega)]; exact (hv i).2⟩
      have hi := mCheckTritZero_spec x α hR (vecPair R base s hbase i)
        (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega) (v i) st hvi
      refine ⟨?_, fun r hr => by rw [hi.2 r hr, hst.2 r hr]⟩
      rw [hi.1, Bool.and_eq_true, decide_eq_true_iff, hst.1]
      constructor
      · rintro ⟨⟨hs0, hall⟩, hvi0⟩
        refine ⟨hs0, fun u hu => ?_⟩
        by_cases hui : u.val = i.val
        · have : u = i := Fin.ext hui; subst this; exact hvi0
        · exact hall u (by omega)
      · rintro ⟨hs0, hall⟩
        exact ⟨⟨hs0, fun u hu => hall u (by omega)⟩, hall i (by omega)⟩)
  refine ⟨?_, hrun.2⟩
  unfold mVecCheckZero
  rw [hrun.1]
  constructor
  · rintro ⟨hs0, hall⟩
    exact ⟨hs0, funext fun u => hall u u.isLt⟩
  · rintro ⟨hs0, rfl⟩
    exact ⟨hs0, fun _ _ => rfl⟩

end VecMacroLayer

section GridHelpers

abbrev EGrid (h n : ℕ) := (Fin (h + 1) × Fin n) ⊕ (Fin h × Fin (n + 1))

def keyGrid (h n : ℕ) : EGrid h n → ℕ :=
  Sum.elim
    (fun z => z.1.val * (2 * n + 1) + z.2.val)
    (fun z => z.1.val * (2 * n + 1) + n + z.2.val)

def flatGrid (h n : ℕ) (x : EGrid h n → ZMod 3) : Prop :=
  ∀ (i : Fin h) (j : Fin n),
    x (Sum.inl (i.castSucc, j)) + x (Sum.inr (i, j.succ)) =
      x (Sum.inl (i.succ, j)) + x (Sum.inr (i, j.castSucc))

lemma nat_mul_add_inj {m a1 a2 r1 r2 : ℕ} (h1 : r1 < m) (h2 : r2 < m)
    (heq : a1 * m + r1 = a2 * m + r2) : a1 = a2 ∧ r1 = r2 := by
  have ha : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | hEq | hgt
    · have : (a1 + 1) * m ≤ a2 * m := Nat.mul_le_mul_right m hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · exact hEq
    · have : (a2 + 1) * m ≤ a1 * m := Nat.mul_le_mul_right m hgt
      rw [Nat.add_mul, one_mul] at this; omega
  subst ha
  exact ⟨rfl, by omega⟩

lemma keyGrid_injective (h n : ℕ) : Function.Injective (keyGrid h n) := by
  intro e1 e2 heq
  cases e1 with
  | inl z1 =>
    cases e2 with
    | inl z2 =>
      simp only [keyGrid, Sum.elim_inl] at heq
      have h1 := z1.2.isLt; have h2 := z2.2.isLt
      have ⟨ha, hr⟩ := nat_mul_add_inj (m := 2 * n + 1) (by omega) (by omega) heq
      exact congrArg Sum.inl (Prod.ext (Fin.ext ha) (Fin.ext hr))
    | inr z2 =>
      simp only [keyGrid, Sum.elim_inl, Sum.elim_inr] at heq
      have heq' : z1.1.val * (2 * n + 1) + z1.2.val = z2.1.val * (2 * n + 1) + (n + z2.2.val) := by omega
      have h1 := z1.2.isLt; have h2 := z2.2.isLt
      have ⟨_, hr⟩ := nat_mul_add_inj (m := 2 * n + 1) (by omega) (by omega) heq'
      omega
  | inr z1 =>
    cases e2 with
    | inl z2 =>
      simp only [keyGrid, Sum.elim_inl, Sum.elim_inr] at heq
      have heq' : z1.1.val * (2 * n + 1) + (n + z1.2.val) = z2.1.val * (2 * n + 1) + z2.2.val := by omega
      have h1 := z1.2.isLt; have h2 := z2.2.isLt
      have ⟨_, hr⟩ := nat_mul_add_inj (m := 2 * n + 1) (by omega) (by omega) heq'
      omega
    | inr z2 =>
      simp only [keyGrid, Sum.elim_inr] at heq
      have heq' : z1.1.val * (2 * n + 1) + (n + z1.2.val) = z2.1.val * (2 * n + 1) + (n + z2.2.val) := by omega
      have h1 := z1.2.isLt; have h2 := z2.2.isLt
      have ⟨ha, hr⟩ := nat_mul_add_inj (m := 2 * n + 1) (by omega) (by omega) heq'
      exact congrArg Sum.inr (Prod.ext (Fin.ext ha) (Fin.ext (by omega)))

lemma keyGrid_lt (h n : ℕ) (e : EGrid h n) : keyGrid h n e < h * (2 * n + 1) + n := by
  cases e with
  | inl z =>
    simp only [keyGrid, Sum.elim_inl]
    have h1 : z.1.val * (2 * n + 1) ≤ h * (2 * n + 1) := Nat.mul_le_mul_right _ (by have := z.1.isLt; omega)
    have h2 := z.2.isLt
    omega
  | inr z =>
    simp only [keyGrid, Sum.elim_inr]
    have h1 : (z.1.val + 1) * (2 * n + 1) ≤ h * (2 * n + 1) := Nat.mul_le_mul_right _ z.1.isLt
    rw [Nat.add_mul, one_mul] at h1
    have h2 := z.2.isLt
    omega

lemma flatGrid_perm_iff (h n : ℕ) (σ : Equiv.Perm (ZMod 3)) (x : EGrid h n → ZMod 3) :
    flatGrid h n (fun e => σ.symm (x e)) ↔ flatGrid h n x := by
  unfold flatGrid
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact perm_zmod3_affine σ.symm _ _ _ _

lemma execProg_readIn_spec {E : Type} {R s : ℕ} (x : E → ZMod 3) (α : Fin s → ZMod 3)
    (e : E) (p : Fin R × Fin R) (hne : p.1 ≠ p.2) (st : Fin R → Bool) :
    holdsTrit (execProg x α [.rReadIn e p.1 p.2 hne] st) p (x e) ∧
    ∀ r : Fin R, r ≠ p.1 → r ≠ p.2 → execProg x α [.rReadIn e p.1 p.2 hne] st r = st r := by
  refine ⟨⟨?_, ?_⟩, fun r h1 h2 => ?_⟩
  · simp [execProg, execInstr]
  · simp [execProg, execInstr, hne.symm]
  · simp [execProg, execInstr, h1, h2]

lemma readsInOrder_finRange_cap {E : Type} {R s : ℕ} (key : E → ℕ)
    (k step base lim : ℕ) (f : Fin k → List (RegInstr E R s))
    (hf : ∀ i : Fin k,
      ReadsInOrder key (f i) (min (base + i.val * step) lim) (min (base + (i.val + 1) * step) lim)) :
    ReadsInOrder key ((List.finRange k).flatMap f) (min base lim) (min (base + k * step) lim) := by
  induction k generalizing base with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, zero_mul, add_zero]
    exact readsInOrder_of_noReads key [] (min base lim) noReads_nil
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have h0 : ReadsInOrder key (f 0) (min base lim) (min (base + step) lim) := by
      simpa using hf 0
    have hrest : ReadsInOrder key ((List.finRange k).flatMap (fun i => f i.succ))
        (min (base + step) lim) (min (base + step + k * step) lim) := by
      apply ih (base + step) (fun i => f i.succ)
      intro i
      have hi := hf i.succ
      have h1 : base + i.succ.val * step = base + step + i.val * step := by
        simp only [Fin.val_succ]; ring
      have h2 : base + (i.succ.val + 1) * step = base + step + (i.val + 1) * step := by
        simp only [Fin.val_succ]; ring
      rwa [h1, h2] at hi
    have hend : base + step + k * step = base + (k + 1) * step := by ring
    rw [hend] at hrest
    exact readsInOrder_append_le key _ _ (min base lim) (min (base + step) lim)
      (min (base + (k + 1) * step) lim) (by omega) (by omega) h0 hrest

lemma length_finRange_flatMap_sum {α : Type*} (k : ℕ) (f : Fin k → List α) :
    ((List.finRange k).flatMap f).length = ∑ i : Fin k, (f i).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append,
      ih (fun i => f i.succ), Fin.sum_univ_succ]

lemma length_double_finRange_if_lt {α : Type*} (K L s n B : ℕ) (hs : 0 < s)
    (f : Fin K → Fin L → List α)
    (hf : ∀ ck r, (f ck r).length ≤ if ck.val * (s * L) + r.val * s < n then B else 0) :
    ((List.finRange K).flatMap fun ck => (List.finRange L).flatMap fun r => f ck r).length ≤
      (n / s + 1) * B := by
  rw [length_finRange_flatMap_sum]
  have h1 : ∑ ck : Fin K, ((List.finRange L).flatMap fun r => f ck r).length =
      ∑ p : Fin K × Fin L, (f p.1 p.2).length := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ck _ => ?_
    exact length_finRange_flatMap_sum L (fun r => f ck r)
  rw [h1]
  have hle : ∑ p : Fin K × Fin L, (f p.1 p.2).length ≤
      ∑ p : Fin K × Fin L, if p.1.val * (s * L) + p.2.val * s < n then B else 0 :=
    Finset.sum_le_sum fun p _ => hf p.1 p.2
  refine le_trans hle ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right B ?_
  let S := Finset.univ.filter (fun p : Fin K × Fin L => p.1.val * (s * L) + p.2.val * s < n)
  have hcard : S.card ≤ (Finset.univ : Finset (Fin (n / s + 1))).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => ⟨min (p.1.val * L + p.2.val) (n / s), by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro p1 hp1 p2 hp2 hEq
    have hlt1 : p1.1.val * (s * L) + p1.2.val * s < n := (Finset.mem_filter.mp hp1).2
    have hlt2 : p2.1.val * (s * L) + p2.2.val * s < n := (Finset.mem_filter.mp hp2).2
    have hle1 : p1.1.val * L + p1.2.val ≤ n / s := by
      rw [Nat.le_div_iff_mul_le hs]
      have : (p1.1.val * L + p1.2.val) * s = p1.1.val * (s * L) + p1.2.val * s := by ring
      omega
    have hle2 : p2.1.val * L + p2.2.val ≤ n / s := by
      rw [Nat.le_div_iff_mul_le hs]
      have : (p2.1.val * L + p2.2.val) * s = p2.1.val * (s * L) + p2.2.val * s := by ring
      omega
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    rw [Nat.min_eq_left hle1, Nat.min_eq_left hle2] at hv
    have ⟨hck, hr⟩ := nat_mul_add_inj p1.2.isLt p2.2.isLt hv
    exact Prod.ext (Fin.ext hck) (Fin.ext hr)
  simpa using hcard

lemma nat_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [pow_succ]; omega

end GridHelpers

section Case1Layer

def R1 (n : ℕ) : ℕ := 13 + 2 * n

def ok1 (n : ℕ) : Fin (R1 n) := ⟨0, by unfold R1; omega⟩

def prevV1 (n : ℕ) : Fin (R1 n) × Fin (R1 n) := mkPair (R1 n) 9 (by unfold R1; omega)

def curIn1 (n : ℕ) : Fin (R1 n) × Fin (R1 n) := mkPair (R1 n) 11 (by unfold R1; omega)

def row1 (n : ℕ) (j : Fin n) : Fin (R1 n) × Fin (R1 n) :=
  mkPair (R1 n) (13 + 2 * j.val) (by unfold R1; have := j.isLt; omega)

def c1Row0 (h n : ℕ) : List (RegInstr (EGrid h n) (R1 n) 0) :=
  (List.finRange n).flatMap fun j =>
    [.rReadIn (Sum.inl (⟨0, by omega⟩, j)) (row1 n j).1 (row1 n j).2
      (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)]

def c1VLoop (h n : ℕ) (i : Fin h) : List (RegInstr (EGrid h n) (R1 n) 0) :=
  (List.finRange n).flatMap fun j =>
    [.rReadIn (Sum.inr (i, j.succ)) (curIn1 n).1 (curIn1 n).2
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)] ++
    mAddTritInto (by unfold R1; omega) (row1 n j) (curIn1 n)
      (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
      (by dsimp only [curIn1, mkPair]; omega) (by dsimp only [curIn1, mkPair]; omega) ++
    mSubTritInto (by unfold R1; omega) (row1 n j) (prevV1 n)
      (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
      (by dsimp only [prevV1, mkPair]; omega) (by dsimp only [prevV1, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega) ++
    mCopyTrit (curIn1 n) (prevV1 n)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)

def c1HLoop (h n : ℕ) (i : Fin h) : List (RegInstr (EGrid h n) (R1 n) 0) :=
  (List.finRange n).flatMap fun j =>
    [.rReadIn (Sum.inl (i.succ, j)) (curIn1 n).1 (curIn1 n).2
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)] ++
    mCheckTritEq (by unfold R1; omega) (row1 n j) (curIn1 n)
      (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
      (by dsimp only [curIn1, mkPair]; omega) (by dsimp only [curIn1, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega) ++
    mCopyTrit (curIn1 n) (row1 n j)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)

def c1Strip (h n : ℕ) (i : Fin h) : List (RegInstr (EGrid h n) (R1 n) 0) :=
  [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV1 n).1 (prevV1 n).2
    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)] ++
  c1VLoop h n i ++ c1HLoop h n i

def progCase1 (h n : ℕ) : List (RegInstr (EGrid h n) (R1 n) 0) :=
  [.rConst (ok1 n) true] ++ c1Row0 h n ++ (List.finRange h).flatMap (c1Strip h n)

lemma progCase1_noFrees (h n : ℕ) : NoFrees (progCase1 h n) := by
  refine noFrees_append _ _ (noFrees_append _ _
    (noFrees_cons _ _ rfl noFrees_nil)
    (noFrees_flatMap _ _ fun _ _ => noFrees_cons _ _ rfl noFrees_nil))
    (noFrees_flatMap _ _ fun i _ => ?_)
  refine noFrees_append _ _ (noFrees_append _ _
    (noFrees_cons _ _ rfl noFrees_nil)
    (noFrees_flatMap _ _ fun j _ => noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
      (noFrees_cons _ _ rfl noFrees_nil) (mAddTritInto_noFrees _ _ _ _ _ _ _))
      (mSubTritInto_noFrees _ _ _ _ _ _ _ _)) (mCopyTrit_noFrees _ _ _ _)))
    (noFrees_flatMap _ _ fun j _ => noFrees_append _ _ (noFrees_append _ _
      (noFrees_cons _ _ rfl noFrees_nil) (mCheckTritEq_noFrees _ _ _ _ _ _ _ _))
      (mCopyTrit_noFrees _ _ _ _))

lemma progCase1_reads (h n : ℕ) :
    ReadsInOrder (keyGrid h n) (progCase1 h n) 0 (h * (2 * n + 1) + n) := by
  have hrow0 : ReadsInOrder (keyGrid h n) (c1Row0 h n) 0 n := by
    have h0 := readsInOrder_range_flatMap (s := 0) (keyGrid h n) n 1 0
      (fun j => [.rReadIn (Sum.inl (⟨0, by omega⟩, j)) (row1 n j).1 (row1 n j).2
        (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)])
      (fun j => by
        have hk : keyGrid h n (Sum.inl (⟨0, by omega⟩, j)) = 0 + j.val * 1 := by
          simp [keyGrid]
        have h1 : 0 + (j.val + 1) * 1 = keyGrid h n (Sum.inl (⟨0, by omega⟩, j)) + 1 := by omega
        rw [← hk, h1]
        exact readsInOrder_single (s := 0) (keyGrid h n) (keyGrid_injective h n) _ _ _ _)
    simpa [c1Row0] using h0
  have hstrips : ReadsInOrder (keyGrid h n) ((List.finRange h).flatMap (c1Strip h n))
      n (n + h * (2 * n + 1)) := by
    refine readsInOrder_range_flatMap (keyGrid h n) h (2 * n + 1) n (c1Strip h n) fun i => ?_
    let base := n + i.val * (2 * n + 1)
    have hv0 : ReadsInOrder (s := 0) (keyGrid h n)
        [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV1 n).1 (prevV1 n).2
          (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)]
        base (base + 1) := by
      have hk : keyGrid h n (Sum.inr (i, ⟨0, by omega⟩)) = base := by
        simp [keyGrid, base]; omega
      rw [← hk]
      exact readsInOrder_single (s := 0) (keyGrid h n) (keyGrid_injective h n) _ _ _ _
    have hvloop : ReadsInOrder (keyGrid h n) (c1VLoop h n i) (base + 1) (base + 1 + n) := by
      unfold c1VLoop
      have heqN : base + 1 + n * 1 = base + 1 + n := by ring
      rw [← heqN]
      refine readsInOrder_range_flatMap (keyGrid h n) n 1 (base + 1) _ fun j => ?_
      have hk : keyGrid h n (Sum.inr (i, j.succ)) = base + 1 + j.val * 1 := by
        simp [keyGrid, base]; omega
      have hr1 : ReadsInOrder (s := 0) (keyGrid h n)
          [.rReadIn (Sum.inr (i, j.succ)) (curIn1 n).1 (curIn1 n).2
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)]
          (base + 1 + j.val * 1) (base + 1 + (j.val + 1) * 1) := by
        have h1 : base + 1 + (j.val + 1) * 1 = keyGrid h n (Sum.inr (i, j.succ)) + 1 := by omega
        rw [← hk, h1]
        exact readsInOrder_single (s := 0) (keyGrid h n) (keyGrid_injective h n) _ _ _ _
      exact readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
        (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
          (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl hr1
            (readsInOrder_of_noReads _ _ _ (mAddTritInto_noReads _ _ _ _ _ _ _)))
          (readsInOrder_of_noReads _ _ _ (mSubTritInto_noReads _ _ _ _ _ _ _ _)))
        (readsInOrder_of_noReads _ _ _ (mCopyTrit_noReads _ _ _ _))
    have hhloop : ReadsInOrder (keyGrid h n) (c1HLoop h n i) (base + 1 + n) (base + 1 + n + n) := by
      unfold c1HLoop
      have heqN : base + 1 + n + n * 1 = base + 1 + n + n := by ring
      rw [← heqN]
      refine readsInOrder_range_flatMap (keyGrid h n) n 1 (base + 1 + n) _ fun j => ?_
      have hk : keyGrid h n (Sum.inl (i.succ, j)) = base + 1 + n + j.val * 1 := by
        simp only [keyGrid, Sum.elim_inl, Fin.val_succ, base]; ring
      have hr1 : ReadsInOrder (s := 0) (keyGrid h n)
          [.rReadIn (Sum.inl (i.succ, j)) (curIn1 n).1 (curIn1 n).2
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)]
          (base + 1 + n + j.val * 1) (base + 1 + n + (j.val + 1) * 1) := by
        have h1 : base + 1 + n + (j.val + 1) * 1 = keyGrid h n (Sum.inl (i.succ, j)) + 1 := by omega
        rw [← hk, h1]
        exact readsInOrder_single (s := 0) (keyGrid h n) (keyGrid_injective h n) _ _ _ _
      exact readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
        (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl hr1
          (readsInOrder_of_noReads _ _ _ (mCheckTritEq_noReads _ _ _ _ _ _ _ _)))
        (readsInOrder_of_noReads _ _ _ (mCopyTrit_noReads _ _ _ _))
    have hend : base + 1 + n + n = n + (i.val + 1) * (2 * n + 1) := by dsimp only [base]; ring
    rw [hend] at hhloop
    exact readsInOrder_append_le _ _ _ base (base + 1 + n) (n + (i.val + 1) * (2 * n + 1))
      (by omega) (by dsimp only [base]; nlinarith)
      (readsInOrder_append_le _ _ _ base (base + 1) (base + 1 + n) (by omega) (by omega) hv0 hvloop)
      hhloop
  have hinit : ReadsInOrder (s := 0) (keyGrid h n) [.rConst (ok1 n) true] 0 0 :=
    readsInOrder_of_noReads (s := 0) _ _ 0 (noReads_cons _ _ rfl noReads_nil)
  have hcomm : n + h * (2 * n + 1) = h * (2 * n + 1) + n := Nat.add_comm _ _
  rw [hcomm] at hstrips
  exact readsInOrder_append_le _ _ _ 0 n (h * (2 * n + 1) + n) (Nat.zero_le _) (by omega)
    (readsInOrder_append_le _ _ _ 0 0 n le_rfl (Nat.zero_le _) hinit hrow0) hstrips

lemma progCase1_len (h n : ℕ) : (progCase1 h n).length ≤ 1 + n + h * (1 + 172 * n) := by
  unfold progCase1
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hr0 : (c1Row0 h n).length ≤ n * 1 :=
    length_finRange_flatMap_le n 1 _ (fun _ => by simp)
  have hst : ((List.finRange h).flatMap (c1Strip h n)).length ≤ h * (1 + 172 * n) := by
    refine length_finRange_flatMap_le h (1 + 172 * n) (c1Strip h n) fun i => ?_
    unfold c1Strip
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hv : (c1VLoop h n i).length ≤ n * 105 := by
      unfold c1VLoop
      refine length_finRange_flatMap_le n 105 _ fun j => ?_
      simp only [List.length_append, List.length_cons, List.length_nil, mAddTritInto_len,
        mSubTritInto_len, mCopyTrit]
      omega
    have hh : (c1HLoop h n i).length ≤ n * 67 := by
      unfold c1HLoop
      refine length_finRange_flatMap_le n 67 _ fun j => ?_
      simp only [List.length_append, List.length_cons, List.length_nil, mCheckTritEq_len, mCopyTrit]
      omega
    omega
  omega

lemma progCase1_spec (h n : ℕ) (xRel : EGrid h n → ZMod 3) (α : Fin 0 → ZMod 3) :
    execProg xRel α (progCase1 h n) (fun _ => false) (ok1 n) = true ↔ flatGrid h n xRel := by
  unfold progCase1
  simp only [execProg_append]
  set st0 := execProg xRel α [.rConst (ok1 n) true] (fun _ => false)
  have hst0_ok : st0 (ok1 n) = true := by simp [st0, execProg, execInstr]
  set st1 := execProg xRel α (c1Row0 h n) st0
  have hrow0 : st1 (ok1 n) = true ∧ ∀ j : Fin n, holdsTrit st1 (row1 n j) (xRel (Sum.inl (⟨0, by omega⟩, j))) := by
    let P : ℕ → (Fin (R1 n) → Bool) → Prop := fun m st =>
      st (ok1 n) = true ∧ ∀ j : Fin n, j.val < m → holdsTrit st (row1 n j) (xRel (Sum.inl (⟨0, by omega⟩, j)))
    have hrun := execProg_finRange_flatMap xRel α n _ P st0 ⟨hst0_ok, fun j hj => by omega⟩
      (fun j st hst => by
        have hr := execProg_readIn_spec xRel α (Sum.inl (⟨0, by omega⟩, j)) (row1 n j)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega) st
        refine ⟨?_, fun j' hj' => ?_⟩
        · rw [hr.2 (ok1 n) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)]
          exact hst.1
        · by_cases hEq : j' = j
          · subst hEq; exact hr.1
          · have hv : j'.val ≠ j.val := fun heq => hEq (Fin.ext heq)
            have hp := hst.2 j' (by omega)
            exact ⟨by rw [hr.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                        (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)]; exact hp.1,
                   by rw [hr.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                        (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)]; exact hp.2⟩)
    exact ⟨hrun.1, fun j => hrun.2 j j.isLt⟩
  let Pstrip : ℕ → (Fin (R1 n) → Bool) → Prop := fun m st =>
    (st (ok1 n) = true ↔ ∀ (i : Fin h), i.val < m → ∀ j : Fin n,
      xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) =
        xRel (Sum.inl (i.succ, j)) + xRel (Sum.inr (i, j.castSucc))) ∧
    (∀ hm : m ≤ h, ∀ j : Fin n, holdsTrit st (row1 n j) (xRel (Sum.inl (⟨m, by omega⟩, j))))
  have hstrips := execProg_finRange_flatMap xRel α h (c1Strip h n) Pstrip st1
    ⟨by simp [hrow0.1], fun _ j => hrow0.2 j⟩
    (fun i st hst => by
      have hi_le : i.val ≤ h := Nat.le_of_lt i.isLt
      have hrow_in : ∀ j : Fin n, holdsTrit st (row1 n j) (xRel (Sum.inl (i.castSucc, j))) := fun j =>
        hst.2 hi_le j
      unfold c1Strip
      simp only [execProg_append]
      set stA := execProg xRel α [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV1 n).1 (prevV1 n).2 _] st
      have hA := execProg_readIn_spec xRel α (Sum.inr (i, ⟨0, by omega⟩)) (prevV1 n)
        (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega) st
      have hstA_ok : stA (ok1 n) = st (ok1 n) :=
        hA.2 (ok1 n) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, prevV1, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, prevV1, mkPair] at this; omega)
      have hstA_row : ∀ j : Fin n, holdsTrit stA (row1 n j) (xRel (Sum.inl (i.castSucc, j))) := fun j =>
        ⟨by dsimp only [stA]; rw [hA.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)]; exact (hrow_in j).1,
         by dsimp only [stA]; rw [hA.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)]; exact (hrow_in j).2⟩
      set stB := execProg xRel α (c1VLoop h n i) stA
      have hB : stB (ok1 n) = stA (ok1 n) ∧
          ∀ j : Fin n, holdsTrit stB (row1 n j)
            (xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) - xRel (Sum.inr (i, j.castSucc))) := by
        let PV : ℕ → (Fin (R1 n) → Bool) → Prop := fun m sV =>
          sV (ok1 n) = stA (ok1 n) ∧
          (∀ hm : m ≤ n, holdsTrit sV (prevV1 n) (xRel (Sum.inr (i, ⟨m, by omega⟩)))) ∧
          ∀ j : Fin n, holdsTrit sV (row1 n j)
            (if j.val < m then
              xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) - xRel (Sum.inr (i, j.castSucc))
             else xRel (Sum.inl (i.castSucc, j)))
        have hrunV : PV n stB := by
          unfold stB c1VLoop
          refine execProg_finRange_flatMap xRel α n _ PV stA
            ⟨rfl, fun _ => hA.1, fun j => by simpa using hstA_row j⟩
            (fun j sV hsV => by
            simp only [execProg_append]
            have hprev_j : holdsTrit sV (prevV1 n) (xRel (Sum.inr (i, j.castSucc))) := hsV.2.1 (Nat.le_of_lt j.isLt)
            have hrow_j : holdsTrit sV (row1 n j) (xRel (Sum.inl (i.castSucc, j))) := by simpa using hsV.2.2 j
            set sV1 := execProg xRel α [.rReadIn (Sum.inr (i, j.succ)) (curIn1 n).1 (curIn1 n).2 _] sV
            have h1 := execProg_readIn_spec xRel α (Sum.inr (i, j.succ)) (curIn1 n)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega) sV
            have hsV1_rowj : holdsTrit sV1 (row1 n j) (xRel (Sum.inl (i.castSucc, j))) :=
              ⟨by dsimp only [sV1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)]; exact hrow_j.1,
               by dsimp only [sV1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)]; exact hrow_j.2⟩
            have hsV1_prev : holdsTrit sV1 (prevV1 n) (xRel (Sum.inr (i, j.castSucc))) :=
              ⟨by dsimp only [sV1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, curIn1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, curIn1, mkPair] at this; omega)]; exact hprev_j.1,
               by dsimp only [sV1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, curIn1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, curIn1, mkPair] at this; omega)]; exact hprev_j.2⟩
            set sV2 := execProg xRel α (mAddTritInto (by unfold R1; omega) (row1 n j) (curIn1 n) _ _ _ _) sV1
            have h2 := mAddTritInto_spec xRel α (by unfold R1; omega) (row1 n j) (curIn1 n)
              (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
              (by dsimp only [curIn1, mkPair]; omega) (by dsimp only [curIn1, mkPair]; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
              _ _ sV1 hsV1_rowj h1.1
            have hsV2_prev : holdsTrit sV2 (prevV1 n) (xRel (Sum.inr (i, j.castSucc))) :=
              ⟨by dsimp only [sV2]; rw [h2.2 _ (Or.inr (by dsimp only [prevV1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, row1, mkPair] at this; omega)]; exact hsV1_prev.1,
               by dsimp only [sV2]; rw [h2.2 _ (Or.inr (by dsimp only [prevV1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, row1, mkPair] at this; omega)]; exact hsV1_prev.2⟩
            have hsV2_cur : holdsTrit sV2 (curIn1 n) (xRel (Sum.inr (i, j.succ))) :=
              ⟨by dsimp only [sV2]; rw [h2.2 _ (Or.inr (by dsimp only [curIn1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)]; exact h1.1.1,
               by dsimp only [sV2]; rw [h2.2 _ (Or.inr (by dsimp only [curIn1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)]; exact h1.1.2⟩
            set sV3 := execProg xRel α (mSubTritInto (by unfold R1; omega) (row1 n j) (prevV1 n) _ _ _ _ _) sV2
            have h3 := mSubTritInto_spec xRel α (by unfold R1; omega) (row1 n j) (prevV1 n)
              (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
              (by dsimp only [prevV1, mkPair]; omega) (by dsimp only [prevV1, mkPair]; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)
              ⟨by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega,
               by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega,
               by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega,
               by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega⟩
              _ _ sV2 h2.1 hsV2_prev
            have hsV3_cur : holdsTrit sV3 (curIn1 n) (xRel (Sum.inr (i, j.succ))) :=
              ⟨by dsimp only [sV3]; rw [h3.2 _ (Or.inr (by dsimp only [curIn1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)]; exact hsV2_cur.1,
               by dsimp only [sV3]; rw [h3.2 _ (Or.inr (by dsimp only [curIn1, mkPair]; omega))
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)]; exact hsV2_cur.2⟩
            have h4 := mCopyTrit_spec xRel α (curIn1 n) (prevV1 n)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)
              _ sV3 hsV3_cur
            refine ⟨?_, fun _ => h4.1, fun j' => ?_⟩
            · rw [h4.2 (ok1 n) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, prevV1, mkPair] at this; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, prevV1, mkPair] at this; omega)]
              dsimp only [sV3]
              rw [h3.2 (ok1 n) (Or.inl rfl)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)]
              dsimp only [sV2]
              rw [h2.2 (ok1 n) (Or.inl rfl)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)]
              dsimp only [sV1]
              rw [h1.2 (ok1 n)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, curIn1, mkPair] at this; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, curIn1, mkPair] at this; omega)]
              exact hsV.1
            · by_cases hEq : j' = j
              · subst hEq
                simp only [Nat.lt_succ_self, ↓reduceIte]
                exact ⟨by rw [h4.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)
                            (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)]; exact h3.1.1,
                       by rw [h4.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)
                            (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, prevV1, mkPair] at this; omega)]; exact h3.1.2⟩
              · have hv : j'.val ≠ j.val := fun h => hEq (Fin.ext h)
                have hcond : (j'.val < j.val + 1) ↔ (j'.val < j.val) := by omega
                have hpres : ∀ r : Fin (R1 n), (r = (row1 n j').1 ∨ r = (row1 n j').2) →
                    execProg xRel α (mCopyTrit (curIn1 n) (prevV1 n)
                      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)
                      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, prevV1, mkPair] at this; omega)) sV3 r = sV r := by
                  intro r hr
                  have hr13 : 13 ≤ r.val := by rcases hr with rfl | rfl <;> (dsimp only [row1, mkPair]; omega)
                  have hrj1 : r ≠ (row1 n j).1 := by
                    rcases hr with rfl | rfl <;> (intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                  have hrj2 : r ≠ (row1 n j).2 := by
                    rcases hr with rfl | rfl <;> (intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                  rw [h4.2 r (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV1, mkPair] at this; omega)]
                  dsimp only [sV3]
                  rw [h3.2 r (Or.inr (by omega)) hrj1 hrj2]
                  dsimp only [sV2]
                  rw [h2.2 r (Or.inr (by omega)) hrj1 hrj2]
                  dsimp only [sV1]
                  exact h1.2 r (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)
                simp only [hcond]
                exact ⟨by rw [hpres _ (Or.inl rfl)]; exact (hsV.2.2 j').1,
                       by rw [hpres _ (Or.inr rfl)]; exact (hsV.2.2 j').2⟩)
        exact ⟨hrunV.1, fun j => by simpa [j.isLt] using hrunV.2.2 j⟩
      let PH : ℕ → (Fin (R1 n) → Bool) → Prop := fun m sH =>
        (sH (ok1 n) = true ↔ stB (ok1 n) = true ∧ ∀ j : Fin n, j.val < m →
          xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) =
            xRel (Sum.inl (i.succ, j)) + xRel (Sum.inr (i, j.castSucc))) ∧
        ∀ j : Fin n, holdsTrit sH (row1 n j)
          (if j.val < m then xRel (Sum.inl (i.succ, j))
           else xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) - xRel (Sum.inr (i, j.castSucc)))
      have hrunH : PH n (execProg xRel α (c1HLoop h n i) stB) := by
        unfold c1HLoop
        refine execProg_finRange_flatMap xRel α n _ PH stB
          ⟨by simp, fun j => by simpa using hB.2 j⟩
          (fun j sH hsH => by
          simp only [execProg_append]
          have hrow_j : holdsTrit sH (row1 n j)
              (xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) - xRel (Sum.inr (i, j.castSucc))) := by
            simpa using hsH.2 j
          set sH1 := execProg xRel α [.rReadIn (Sum.inl (i.succ, j)) (curIn1 n).1 (curIn1 n).2 _] sH
          have h1 := execProg_readIn_spec xRel α (Sum.inl (i.succ, j)) (curIn1 n)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega) sH
          have hsH1_ok : sH1 (ok1 n) = sH (ok1 n) :=
            h1.2 (ok1 n) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, curIn1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, curIn1, mkPair] at this; omega)
          have hsH1_rowj : holdsTrit sH1 (row1 n j)
              (xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) - xRel (Sum.inr (i, j.castSucc))) :=
            ⟨by dsimp only [sH1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)
                  (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)]; exact hrow_j.1,
             by dsimp only [sH1]; rw [h1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)
                  (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, curIn1, mkPair] at this; omega)]; exact hrow_j.2⟩
          set sH2 := execProg xRel α (mCheckTritEq (by unfold R1; omega) (row1 n j) (curIn1 n) _ _ _ _ _) sH1
          have h2 := mCheckTritEq_spec xRel α (by unfold R1; omega) (row1 n j) (curIn1 n)
            (by dsimp only [row1, mkPair]; omega) (by dsimp only [row1, mkPair]; omega)
            (by dsimp only [curIn1, mkPair]; omega) (by dsimp only [curIn1, mkPair]; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)
            _ _ sH1 hsH1_rowj h1.1
          have hsH2_cur : holdsTrit sH2 (curIn1 n) (xRel (Sum.inl (i.succ, j))) :=
            ⟨by dsimp only [sH2]; rw [h2.2 _ (by dsimp only [curIn1, mkPair]; omega)]; exact h1.1.1,
             by dsimp only [sH2]; rw [h2.2 _ (by dsimp only [curIn1, mkPair]; omega)]; exact h1.1.2⟩
          have h3 := mCopyTrit_spec xRel α (curIn1 n) (row1 n j)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
            _ sH2 hsH2_cur
          refine ⟨?_, fun j' => ?_⟩
          · rw [h3.2 (ok1 n) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp only [ok1, row1, mkPair] at this; omega)]
            dsimp only [sH2]
            change execProg xRel α (mCheckTritEq _ _ _ _ _ _ _ _) sH1 ⟨0, _⟩ = true ↔ _
            rw [h2.1, Bool.and_eq_true, decide_eq_true_iff, sub_eq_iff_eq_add]
            have hsH1_ok' : sH1 ⟨0, by unfold R1; omega⟩ = sH (ok1 n) := hsH1_ok
            rw [hsH1_ok', hsH.1]
            constructor
            · rintro ⟨⟨hb, hall⟩, heqj⟩
              refine ⟨hb, fun j' hj' => ?_⟩
              by_cases hEq : j'.val = j.val
              · have : j' = j := Fin.ext hEq; subst this; exact heqj
              · exact hall j' (by omega)
            · rintro ⟨hb, hall⟩
              exact ⟨⟨hb, fun j' hj' => hall j' (by omega)⟩, hall j (by omega)⟩
          · by_cases hEq : j' = j
            · subst hEq; simpa using h3.1
            · have hv : j'.val ≠ j.val := fun h => hEq (Fin.ext h)
              have hcond : (j'.val < j.val + 1) ↔ (j'.val < j.val) := by omega
              have hpres : ∀ r : Fin (R1 n), (r = (row1 n j').1 ∨ r = (row1 n j').2) →
                  execProg xRel α (mCopyTrit (curIn1 n) (row1 n j)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, row1, mkPair] at this; omega)) sH2 r = sH r := by
                intro r hr
                have hr13 : 13 ≤ r.val := by rcases hr with rfl | rfl <;> (dsimp only [row1, mkPair]; omega)
                have hrj1 : r ≠ (row1 n j).1 := by
                  rcases hr with rfl | rfl <;> (intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                have hrj2 : r ≠ (row1 n j).2 := by
                  rcases hr with rfl | rfl <;> (intro heq; have := congrArg Fin.val heq; dsimp only [row1, mkPair] at this; omega)
                rw [h3.2 r hrj1 hrj2]
                dsimp only [sH2]
                rw [h2.2 r (by omega)]
                dsimp only [sH1]
                exact h1.2 r (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)
                  (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn1, mkPair] at this; omega)
              simp only [hcond]
              exact ⟨by rw [hpres _ (Or.inl rfl)]; exact (hsH.2 j').1,
                     by rw [hpres _ (Or.inr rfl)]; exact (hsH.2 j').2⟩)
      refine ⟨?_, fun _ j => by
        have hj := hrunH.2 j
        simp only [j.isLt, ↓reduceIte] at hj
        exact hj⟩
      rw [hrunH.1, hB.1, hstA_ok, hst.1]
      constructor
      · rintro ⟨hprev, hcur⟩ i' hi' j
        by_cases hEq : i'.val = i.val
        · have : i' = i := Fin.ext hEq; subst this; exact hcur j j.isLt
        · exact hprev i' (by omega) j
      · intro hall
        exact ⟨fun i' hi' j => hall i' (by omega) j, fun j _ => hall i (by omega) j⟩)
  rw [hstrips.1]
  unfold flatGrid
  exact ⟨fun h' i j => h' i i.isLt j, fun h' i _ j => h' i j⟩

lemma case1_solve (h n B : ℕ) (hn : 0 < n) (_hnh : n ≤ h) (hB : 6 ≤ B) (hsmall : n < 9 ∨ B < 54) :
    ∃ (a m D : ℕ) (G : SimpleGraph (EGrid h n ⊕ Fin a))
      (bag : Fin m → Finset (EGrid h n ⊕ Fin a)) (mark : EGrid h n → Fin m),
      0 < D ∧ D ≤ B ∧ D ≤ 6 * n ∧
      (∀ (d : DecidableRel G.Adj) v, (@Finset.filter _ (fun u => G.Adj v u) (fun u => d v u) Finset.univ).card ≤ 100000) ∧
      (∀ (f : Fintype G.edgeSet),
        (h + 1) * n + h * (n + 1) + a + (@SimpleGraph.edgeFinset _ G f).card + m ≤
          100000 * (h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1))) ∧
      (∀ j, (bag j).card ≤ 100000 * (1 + Nat.log 3 (n + 1) + n / B)) ∧
      (∀ v, ∃ j, v ∈ bag j) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
      Function.Injective mark ∧ (∀ i j, keyGrid h n i < keyGrid h n j → mark i < mark j) ∧
      (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      ∀ (x : EGrid h n → ZMod 3)
        (dp : DecidablePred (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)),
        let F := (@Finset.filter _ (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u) dp Finset.univ).card
        (flatGrid h n x → F = 2 * D) ∧ (¬ flatGrid h n x → D ≤ F ∧ 4 * F ≤ 5 * D) := by
  obtain ⟨a, m, G, bag, mark, ha, hm, hdeg, hedge, hbag, hcov, hadj, hrun, hinj, hmono, hinl, hcnt⟩ :=
    transport_compiled (keyGrid h n) (h * (2 * n + 1) + n) (keyGrid_lt h n)
      (progCase1 h n) (ok1 n) (progCase1_reads h n) Fin.elim0
      (fun t idx => idx.elim0) (fun idx => idx.elim0)
  refine ⟨a, m, 6, G, bag, mark, by omega, hB, by omega,
    fun d v => le_trans (hdeg d v) (by omega), ?_, ?_, hcov, hadj, hrun, hinj, hmono, hinl, ?_⟩
  · intro f
    have he := hedge f
    have hlen := progCase1_len h n
    have hR1 : R1 n = 13 + 2 * n := rfl
    have hlog : 1 ≤ 1 + Nat.log 3 (n + 1) := by omega
    have hhn1 : (h + 1) * n ≤ (h + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have hhn2 : h * (n + 1) ≤ (h + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hn_le : n + 1 ≤ (h + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hh_le : h + 1 ≤ (h + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hhn3 : h * n ≤ (h + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hlen2 : (progCase1 h n).length ≤ 175 * ((h + 1) * (n + 1)) := by
      have : h * (1 + 172 * n) = h + 172 * (h * n) := by ring
      omega
    have hR1_le : R1 n ≤ 15 * ((h + 1) * (n + 1)) := by omega
    have h1 : (h + 1) * n + h * (n + 1) + a + (@SimpleGraph.edgeFinset _ G f).card + m ≤
        100000 * ((h + 1) * (n + 1)) := by omega
    have h2 : 100000 * ((h + 1) * (n + 1)) = 100000 * (h + 1) * (n + 1) * 1 := by ring
    calc _ ≤ 100000 * ((h + 1) * (n + 1)) := h1
      _ = 100000 * (h + 1) * (n + 1) * 1 := h2
      _ ≤ 100000 * (h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1)) := Nat.mul_le_mul_left _ hlog
  · intro j
    have hbound : 2 * n + 30 ≤ 200 * (1 + Nat.log 3 (n + 1) + n / B) := by
      rcases hsmall with hn9 | hB54
      · have hpos : 1 ≤ 1 + Nat.log 3 (n + 1) + n / B := le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
        have h200 : 200 * 1 ≤ 200 * (1 + Nat.log 3 (n + 1) + n / B) := Nat.mul_le_mul_left 200 hpos
        omega
      · have hlt : n < (n / B) * B + B := Nat.lt_div_mul_add (by omega)
        have hmul : (n / B) * B ≤ (n / B) * 53 := Nat.mul_le_mul_left _ (by omega)
        have hnb : n ≤ 53 * (n / B) + 53 := by
          have : (n / B) * 53 = 53 * (n / B) := Nat.mul_comm _ _
          omega
        have hpos : 1 + n / B ≤ 1 + Nat.log 3 (n + 1) + n / B := by omega
        have h200 : 200 * (1 + n / B) ≤ 200 * (1 + Nat.log 3 (n + 1) + n / B) := Nat.mul_le_mul_left 200 hpos
        omega
    calc (bag j).card ≤ R1 n + 17 := hbag j
      _ = 2 * n + 30 := by unfold R1; omega
      _ ≤ 200 * (1 + Nat.log 3 (n + 1) + n / B) := hbound
      _ ≤ 100000 * (1 + Nat.log 3 (n + 1) + n / B) := Nat.mul_le_mul_right _ (by decide)
  · intro x dp
    dsimp only
    rw [hcnt x dp]
    have hspec : ∀ (σ : Equiv.Perm (ZMod 3)) (α : Fin 0 → ZMod 3),
        execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n) = true ↔ flatGrid h n x := by
      intro σ α
      rw [progCase1_spec h n, flatGrid_perm_iff]
    constructor
    · intro hf
      have hsum : ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin 0 → ZMod 3,
          (if execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n) then 2 else 1) =
          ∑ _σ : Equiv.Perm (ZMod 3), ∑ _α : Fin 0 → ZMod 3, 2 := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
        have htrue : execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n) = true :=
          (hspec σ α).mpr hf
        simp [htrue]
      rw [hsum]
      simp [Finset.sum_const, card_perm_zmod3]
    · intro hnf
      have hsum : ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin 0 → ZMod 3,
          (if execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n) then 2 else 1) =
          ∑ _σ : Equiv.Perm (ZMod 3), ∑ _α : Fin 0 → ZMod 3, 1 := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
        have hfalse : execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n) = false := by
          cases hb : execProg (fun e => σ.symm (x e)) α (progCase1 h n) (fun _ => false) (ok1 n)
          · rfl
          · exact absurd ((hspec σ α).mp hb) hnf
        simp [hfalse]
      rw [hsum]
      simp [Finset.sum_const, card_perm_zmod3]

end Case1Layer

section Case2Layer

def R2 (s K : ℕ) : ℕ := 15 + 10 * s + 4 * K * s

lemma R2_ge9 (s K : ℕ) : 9 ≤ R2 s K := by unfold R2; omega

def ok2 (s K : ℕ) : Fin (R2 s K) := ⟨0, by unfold R2; omega⟩

def prevV2 (s K : ℕ) : Fin (R2 s K) × Fin (R2 s K) := mkPair (R2 s K) 9 (by unfold R2; omega)

def curIn2 (s K : ℕ) : Fin (R2 s K) × Fin (R2 s K) := mkPair (R2 s K) 11 (by unfold R2; omega)

def topPair2 (s K : ℕ) : Fin (R2 s K) × Fin (R2 s K) := mkPair (R2 s K) 13 (by unfold R2; omega)

def baseAlpha : ℕ := 15
def basePow (s : ℕ) : ℕ := 15 + 2 * s
def baseGrp (s : ℕ) : ℕ := 15 + 4 * s
def baseMulAcc (s : ℕ) : ℕ := 15 + 6 * s
def baseProd (s : ℕ) : ℕ := 15 + 8 * s
def basePrev (s : ℕ) {K : ℕ} (ck : Fin K) : ℕ := 15 + 10 * s + 2 * s * ck.val
def baseCur (s K : ℕ) (ck : Fin K) : ℕ := 15 + 10 * s + 2 * s * K + 2 * s * ck.val

lemma hBoundAlpha (s K : ℕ) : baseAlpha + 2 * s ≤ R2 s K := by unfold baseAlpha R2; omega
lemma hBoundPow (s K : ℕ) : basePow s + 2 * s ≤ R2 s K := by unfold basePow R2; omega
lemma hBoundGrp (s K : ℕ) : baseGrp s + 2 * s ≤ R2 s K := by unfold baseGrp R2; omega
lemma hBoundMulAcc (s K : ℕ) : baseMulAcc s + 2 * s ≤ R2 s K := by unfold baseMulAcc R2; omega
lemma hBoundProd (s K : ℕ) : baseProd s + 2 * s ≤ R2 s K := by unfold baseProd R2; omega

lemma hBoundPrev (s K : ℕ) (ck : Fin K) : basePrev s ck + 2 * s ≤ R2 s K := by
  have h1 : 2 * s * (ck.val + 1) ≤ 2 * s * K := Nat.mul_le_mul_left (2 * s) ck.isLt
  unfold basePrev R2
  nlinarith

lemma hBoundCur (s K : ℕ) (ck : Fin K) : baseCur s K ck + 2 * s ≤ R2 s K := by
  have h1 : 2 * s * (ck.val + 1) ≤ 2 * s * K := Nat.mul_le_mul_left (2 * s) ck.isLt
  unfold baseCur R2
  nlinarith

lemma hDisjPrev_ne (s K : ℕ) (c1 c2 : Fin K) (hne : c1 ≠ c2) :
    basePrev s c1 + 2 * s ≤ basePrev s c2 ∨ basePrev s c2 + 2 * s ≤ basePrev s c1 := by
  have hv : c1.val ≠ c2.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · left
    have : 2 * s * (c1.val + 1) ≤ 2 * s * c2.val := Nat.mul_le_mul_left (2 * s) hlt
    unfold basePrev; nlinarith
  · right
    have : 2 * s * (c2.val + 1) ≤ 2 * s * c1.val := Nat.mul_le_mul_left (2 * s) hgt
    unfold basePrev; nlinarith

lemma hDisjCur_ne (s K : ℕ) (c1 c2 : Fin K) (hne : c1 ≠ c2) :
    baseCur s K c1 + 2 * s ≤ baseCur s K c2 ∨ baseCur s K c2 + 2 * s ≤ baseCur s K c1 := by
  have hv : c1.val ≠ c2.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · left
    have : 2 * s * (c1.val + 1) ≤ 2 * s * c2.val := Nat.mul_le_mul_left (2 * s) hlt
    unfold baseCur; nlinarith
  · right
    have : 2 * s * (c2.val + 1) ≤ 2 * s * c1.val := Nat.mul_le_mul_left (2 * s) hgt
    unfold baseCur; nlinarith

lemma hDisjPrevCur (s K : ℕ) (c1 c2 : Fin K) :
    basePrev s c1 + 2 * s ≤ baseCur s K c2 := by
  have h1 : 2 * s * (c1.val + 1) ≤ 2 * s * K := Nat.mul_le_mul_left (2 * s) c1.isLt
  unfold basePrev baseCur; nlinarith

abbrev holdsK {R s : ℕ} {KF : Type} (e : Vec s ≃ KF) (st : Fin R → Bool)
    (base : ℕ) (hb : base + 2 * s ≤ R) (val : KF) : Prop :=
  holdsVec st base hb (e.symm val)

lemma holdsK_of_vec {R s : ℕ} {KF : Type} (e : Vec s ≃ KF) (st : Fin R → Bool)
    (base : ℕ) (hb : base + 2 * s ≤ R) (v : Vec s) (hv : holdsVec st base hb v) :
    holdsK e st base hb (e v) := by
  unfold holdsK; rwa [e.symm_apply_apply]

lemma vecAdd_symm {s : ℕ} {KF : Type} [Add KF] (e : Vec s ≃ KF)
    (heAdd : ∀ a b, e (vecAdd a b) = e a + e b) (x y : KF) :
    vecAdd (e.symm x) (e.symm y) = e.symm (x + y) :=
  e.injective (by rw [heAdd, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])

lemma vecSub_symm {s : ℕ} {KF : Type} [Sub KF] (e : Vec s ≃ KF)
    (heSub : ∀ a b, e (vecSub a b) = e a - e b) (x y : KF) :
    vecSub (e.symm x) (e.symm y) = e.symm (x - y) :=
  e.injective (by rw [heSub, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])

lemma vecMul_symm {s : ℕ} {KF : Type} [Mul KF] (hs : 0 < s) (c : Vec s) (e : Vec s ≃ KF)
    (heMul : ∀ a b, e (vecMul hs c a b) = e a * e b) (x y : KF) :
    vecMul hs c (e.symm x) (e.symm y) = e.symm (x * y) :=
  e.injective (by rw [heMul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])

lemma holdsVec_pres {R s : ℕ} (st1 st2 : Fin R → Bool) (base : ℕ) (hb : base + 2 * s ≤ R)
    (v : Vec s) (hv : holdsVec st1 base hb v)
    (hpres : ∀ r : Fin R, base ≤ r.val → r.val < base + 2 * s → st2 r = st1 r) :
    holdsVec st2 base hb v := fun u => by
  have hu := u.isLt
  exact ⟨by rw [hpres _ (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)]; exact (hv u).1,
         by rw [hpres _ (by dsimp only [vecPair, mkPair]; omega) (by dsimp only [vecPair, mkPair]; omega)]; exact (hv u).2⟩

def c2HGroup (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) (ck : Fin K) (r : Fin L) :
    List (RegInstr (EGrid h n) (R2 s K) s) :=
  if ck.val * (s * L) + r.val * s < n then
    mVecSet (baseGrp s) (hBoundGrp s K) vecZero ++
    ((List.finRange s).flatMap fun u =>
      if hj : ck.val * (s * L) + r.val * s + u.val < n then
        [.rReadIn (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))
          (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).1
          (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).2
          (vecPair_ne _ _ _ _ _)]
      else []) ++
    mVecMul hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
      (by unfold baseProd; omega) (by unfold baseGrp; omega) (by unfold basePow; omega) (by unfold baseMulAcc; omega)
      (hBoundProd s K) (hBoundGrp s K) (hBoundPow s K) (hBoundMulAcc s K)
      (Or.inl (by unfold baseMulAcc baseProd; omega))
      (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega)) ++
    (if doSubPrev then
      mVecSub (R2_ge9 s K) (basePrev s ck) (baseProd s)
        (by unfold basePrev; omega) (by unfold baseProd; omega) (hBoundPrev s K ck) (hBoundProd s K)
     else []) ++
    (if doAddCur then
      mVecAdd (R2_ge9 s K) (baseCur s K ck) (baseProd s)
        (by unfold baseCur; omega) (by unfold baseProd; omega) (hBoundCur s K ck) (hBoundProd s K)
     else []) ++
    mVecMul hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
      (by unfold basePow; omega) (by unfold basePow; omega) (by unfold baseAlpha; omega) (by unfold baseMulAcc; omega)
      (hBoundPow s K) (hBoundPow s K) (hBoundAlpha s K) (hBoundMulAcc s K)
      (Or.inr (by unfold basePow baseMulAcc; omega))
      (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
  else []

def c2ScanHRow (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  (List.finRange K).flatMap fun ck =>
    mVecSet (basePow s) (hBoundPow s K) vecOne ++
    (List.finRange L).flatMap fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r

def c2VStep (h n s L K : ℕ) (i : Fin h) (ck : Fin K) (r : Fin L) (u : Fin s) :
    List (RegInstr (EGrid h n) (R2 s K) s) :=
  if hj : ck.val * (s * L) + r.val * s + u.val < n then
    let vp := vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u
    [.rReadIn (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩))
      (curIn2 s K).1 (curIn2 s K).2
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)] ++
    mCopyTrit (curIn2 s K) vp
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, vp, vecPair, mkPair, baseGrp] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, vp, vecPair, mkPair, baseGrp] at this; omega) ++
    mSubTritInto (R2_ge9 s K) vp (prevV2 s K)
      (by dsimp only [vp, vecPair, mkPair, baseGrp]; omega) (by dsimp only [vp, vecPair, mkPair, baseGrp]; omega)
      (by dsimp only [prevV2, mkPair]; omega) (by dsimp only [prevV2, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega) ++
    mCopyTrit (curIn2 s K) (prevV2 s K)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, prevV2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, prevV2, mkPair] at this; omega)
  else []

def c2VGroup (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin h) (ck : Fin K) (r : Fin L) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  if ck.val * (s * L) + r.val * s < n then
    mVecSet (baseGrp s) (hBoundGrp s K) vecZero ++
    ((List.finRange s).flatMap (c2VStep h n s L K i ck r)) ++
    mVecMul hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
      (by unfold baseProd; omega) (by unfold baseGrp; omega) (by unfold basePow; omega) (by unfold baseMulAcc; omega)
      (hBoundProd s K) (hBoundGrp s K) (hBoundPow s K) (hBoundMulAcc s K)
      (Or.inl (by unfold baseMulAcc baseProd; omega))
      (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega)) ++
    mVecAdd (R2_ge9 s K) (baseCur s K ck) (baseProd s)
      (by unfold baseCur; omega) (by unfold baseProd; omega) (hBoundCur s K ck) (hBoundProd s K) ++
    mVecMul hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
      (by unfold basePow; omega) (by unfold basePow; omega) (by unfold baseAlpha; omega) (by unfold baseMulAcc; omega)
      (hBoundPow s K) (hBoundPow s K) (hBoundAlpha s K) (hBoundMulAcc s K)
      (Or.inr (by unfold basePow baseMulAcc; omega))
      (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
      (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
  else []

def c2ScanVRow (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (i : Fin h) :
    List (RegInstr (EGrid h n) (R2 s K) s) :=
  [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV2 s K).1 (prevV2 s K).2
    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)] ++
  ((List.finRange K).flatMap fun ck =>
    mVecSet (basePow s) (hBoundPow s K) vecOne ++
    (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r)

def c2ShiftAcc (h n s K : ℕ) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  (List.finRange K).flatMap fun ck =>
    mVecCopy (baseCur s K ck) (basePrev s ck) (hBoundCur s K ck) (hBoundPrev s K ck)
      (Or.inr (hDisjPrevCur s K ck ck)) ++
    mVecSet (baseCur s K ck) (hBoundCur s K ck) vecZero

def c2CheckPrev (h n s K : ℕ) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  (List.finRange K).flatMap fun ck =>
    mVecCheckZero (R2_ge9 s K) (basePrev s ck) (by unfold basePrev; omega) (hBoundPrev s K ck)

def c2Strip (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (i : Fin h) :
    List (RegInstr (EGrid h n) (R2 s K) s) :=
  c2ScanVRow h n s L K hs c i ++
  c2ShiftAcc h n s K ++
  c2ScanHRow h n s L K hs c i.succ true true ++
  c2CheckPrev h n s K

def c2Startup (h n s K : ℕ) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  [.rConst (ok2 s K) true] ++
  ((List.finRange s).map fun u =>
    .rFreeTrit u (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).1
      (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).2 (vecPair_ne _ _ _ _ _))

def c2ZeroAccs (h n s K : ℕ) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  ((List.finRange K).flatMap fun ck => mVecSet (basePrev s ck) (hBoundPrev s K ck) vecZero) ++
  ((List.finRange K).flatMap fun ck => mVecSet (baseCur s K ck) (hBoundCur s K ck) vecZero)

def c2Body (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  c2ZeroAccs h n s K ++
  c2ScanHRow h n s L K hs c ⟨0, by omega⟩ false true ++
  (List.finRange h).flatMap (c2Strip h n s L K hs c)

def progCase2 (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) : List (RegInstr (EGrid h n) (R2 s K) s) :=
  c2Startup h n s K ++ c2Body h n s L K hs c

lemma c2HGroup_noFrees (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) (ck : Fin K) (r : Fin L) :
    NoFrees (c2HGroup h n s L K hs c i doSubPrev doAddCur ck r) := by
  unfold c2HGroup
  by_cases hlt : ck.val * (s * L) + r.val * s < n
  · simp only [hlt, ↓reduceIte]
    refine noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
      (mVecSet_noFrees _ _ _)
      (noFrees_flatMap _ _ fun u _ => by split_ifs; exact noFrees_cons _ _ rfl noFrees_nil; exact noFrees_nil))
      (mVecMul_noFrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      (by split_ifs; exact mVecSub_noFrees _ _ _ _ _ _ _; exact noFrees_nil))
      (by split_ifs; exact mVecAdd_noFrees _ _ _ _ _ _ _; exact noFrees_nil))
      (mVecMul_noFrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · simp only [hlt, ↓reduceIte]
    exact noFrees_nil

lemma c2ScanHRow_noFrees (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) :
    NoFrees (c2ScanHRow h n s L K hs c i doSubPrev doAddCur) :=
  noFrees_flatMap _ _ fun ck _ => noFrees_append _ _ (mVecSet_noFrees _ _ _)
    (noFrees_flatMap _ _ fun r _ => c2HGroup_noFrees h n s L K hs c i doSubPrev doAddCur ck r)

lemma c2VGroup_noFrees (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin h) (ck : Fin K) (r : Fin L) :
    NoFrees (c2VGroup h n s L K hs c i ck r) := by
  unfold c2VGroup
  split_ifs
  · refine noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
      (mVecSet_noFrees _ _ _)
      (noFrees_flatMap _ _ fun u _ => by
        unfold c2VStep
        split_ifs
        · exact noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
            (noFrees_cons _ _ rfl noFrees_nil) (mCopyTrit_noFrees _ _ _ _))
            (mSubTritInto_noFrees _ _ _ _ _ _ _ _)) (mCopyTrit_noFrees _ _ _ _)
        · exact noFrees_nil))
      (mVecMul_noFrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      (mVecAdd_noFrees _ _ _ _ _ _ _))
      (mVecMul_noFrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact noFrees_nil

lemma c2ScanVRow_noFrees (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (i : Fin h) :
    NoFrees (c2ScanVRow h n s L K hs c i) :=
  noFrees_append _ _ (noFrees_cons _ _ rfl noFrees_nil)
    (noFrees_flatMap _ _ fun ck _ => noFrees_append _ _ (mVecSet_noFrees _ _ _)
      (noFrees_flatMap _ _ fun r _ => c2VGroup_noFrees h n s L K hs c i ck r))

lemma c2Body_noFrees (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) :
    NoFrees (c2Body h n s L K hs c) := by
  refine noFrees_append _ _ (noFrees_append _ _
    (noFrees_append _ _
      (noFrees_flatMap _ _ fun _ _ => mVecSet_noFrees _ _ _)
      (noFrees_flatMap _ _ fun _ _ => mVecSet_noFrees _ _ _))
    (c2ScanHRow_noFrees h n s L K hs c ⟨0, by omega⟩ false true))
    (noFrees_flatMap _ _ fun i _ => ?_)
  refine noFrees_append _ _ (noFrees_append _ _ (noFrees_append _ _
    (c2ScanVRow_noFrees h n s L K hs c i)
    (noFrees_flatMap _ _ fun _ _ => noFrees_append _ _ (mVecCopy_noFrees _ _ _ _ _) (mVecSet_noFrees _ _ _)))
    (c2ScanHRow_noFrees h n s L K hs c i.succ true true))
    (noFrees_flatMap _ _ fun _ _ => mVecCheckZero_noFrees _ _ _ _)

lemma c2Startup_len (h n s K : ℕ) : (c2Startup h n s K).length = 1 + s := by
  simp [c2Startup]; omega

def c2FreeStep (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (u : Fin s) :
    Fin (progCase2 h n s L K hs c).length :=
  ⟨1 + u.val, by
    unfold progCase2
    rw [List.length_append, c2Startup_len]
    have := u.isLt; omega⟩

lemma progCase2_freeStep_spec (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) :
    (∀ (t : Fin (progCase2 h n s L K hs c).length) (idx : Fin s),
      (getI (progCase2 h n s L K hs c) t).freeTarget = some idx →
      c2FreeStep h n s L K hs c idx = t) ∧
    (∀ idx : Fin s,
      (getI (progCase2 h n s L K hs c) (c2FreeStep h n s L K hs c idx)).freeTarget = some idx) := by
  have hstart_get : ∀ (t : Fin (c2Startup h n s K).length),
      (getI (c2Startup h n s K) t).freeTarget =
        if h0 : t.val = 0 then none else some ⟨t.val - 1, by have ht : t.val < 1 + s := (by simpa only [c2Startup_len] using t.isLt); omega⟩ := by
    intro t
    unfold getI c2Startup
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte]
      rw [List.getElem_append_left (by simp)]
      simp [RegInstr.freeTarget]
    · have hge : 1 ≤ t.val := by omega
      have hlen1 : ([RegInstr.rConst (ok2 s K) true] : List (RegInstr (EGrid h n) (R2 s K) s)).length = 1 := rfl
      rw [List.getElem_append_right (by simpa [hlen1] using hge)]
      simp only [hlen1, List.getElem_map, List.getElem_finRange, RegInstr.freeTarget, h0, ↓reduceDIte]
      rfl
  constructor
  · intro t idx ht
    unfold progCase2 at ht
    by_cases hlt : t.val < (c2Startup h n s K).length
    · rw [getI_append_left _ _ t hlt, hstart_get ⟨t.val, hlt⟩] at ht
      by_cases h0 : t.val = 0
      · simp [h0] at ht
      · simp only [h0, ↓reduceDIte, Option.some.injEq] at ht
        apply Fin.ext
        have hv := congrArg Fin.val ht
        dsimp only [c2FreeStep] at hv ⊢
        omega
    · have hge : (c2Startup h n s K).length ≤ t.val := Nat.le_of_not_lt hlt
      rw [getI_append_right _ _ t hge] at ht
      have htl : t.val < (c2Startup h n s K).length + (c2Body h n s L K hs c).length := by
        simpa only [progCase2, List.length_append] using t.isLt
      have hnf := c2Body_noFrees h n s L K hs c ⟨t.val - (c2Startup h n s K).length, by omega⟩
      rw [hnf] at ht
      simp at ht
  · intro idx
    unfold progCase2
    have hlt : (c2FreeStep h n s L K hs c idx).val < (c2Startup h n s K).length := by
      dsimp only [c2FreeStep]; rw [c2Startup_len]; have := idx.isLt; omega
    rw [getI_append_left _ _ _ hlt, hstart_get ⟨(c2FreeStep h n s L K hs c idx).val, hlt⟩]
    dsimp only [c2FreeStep]
    simp

lemma c2ScanHRow_reads (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (hcover : n ≤ K * (s * L)) (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) :
    ReadsInOrder (keyGrid h n) (c2ScanHRow h n s L K hs c i doSubPrev doAddCur)
      (i.val * (2 * n + 1)) (i.val * (2 * n + 1) + n) := by
  let rowBase := i.val * (2 * n + 1)
  let rowEnd := rowBase + n
  have hmain : ReadsInOrder (keyGrid h n) (c2ScanHRow h n s L K hs c i doSubPrev doAddCur)
      (min rowBase rowEnd) (min (rowBase + K * (s * L)) rowEnd) := by
    refine readsInOrder_finRange_cap (keyGrid h n) K (s * L) rowBase rowEnd _ fun ck => ?_
    have hpow := readsInOrder_of_noReads (keyGrid h n)
      (mVecSet (basePow s) (hBoundPow s K) vecOne) (min (rowBase + ck.val * (s * L)) rowEnd)
      (mVecSet_noReads _ _ _)
    have hgroups : ReadsInOrder (keyGrid h n)
        ((List.finRange L).flatMap fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r)
        (min (rowBase + ck.val * (s * L)) rowEnd)
        (min (rowBase + ck.val * (s * L) + L * s) rowEnd) := by
      refine readsInOrder_finRange_cap (keyGrid h n) L s (rowBase + ck.val * (s * L)) rowEnd _ fun r => ?_
      unfold c2HGroup
      by_cases hlt : ck.val * (s * L) + r.val * s < n
      · simp only [hlt, ↓reduceIte]
        have hu : ReadsInOrder (s := s) (keyGrid h n)
            ((List.finRange s).flatMap fun u =>
              if hj : ck.val * (s * L) + r.val * s + u.val < n then
                [.rReadIn (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))
                  (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).1
                  (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).2
                  (vecPair_ne _ _ _ _ _)]
              else [])
            (min (rowBase + ck.val * (s * L) + r.val * s) rowEnd)
            (min (rowBase + ck.val * (s * L) + r.val * s + s * 1) rowEnd) := by
          refine readsInOrder_finRange_cap (keyGrid h n) s 1 (rowBase + ck.val * (s * L) + r.val * s) rowEnd _ fun u => ?_
          by_cases hj : ck.val * (s * L) + r.val * s + u.val < n
          · simp only [hj, ↓reduceDIte]
            have hk : keyGrid h n (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩)) =
                min (rowBase + ck.val * (s * L) + r.val * s + u.val * 1) rowEnd := by
              simp only [keyGrid, Sum.elim_inl, rowBase, rowEnd]; omega
            have h1 : min (rowBase + ck.val * (s * L) + r.val * s + (u.val + 1) * 1) rowEnd =
                keyGrid h n (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩)) + 1 := by
              simp only [keyGrid, Sum.elim_inl, rowBase, rowEnd]; omega
            rw [← hk, h1]
            exact readsInOrder_single (keyGrid h n) (keyGrid_injective h n) _ _ _ _
          · simp only [hj, ↓reduceDIte]
            have hmin1 : min (rowBase + ck.val * (s * L) + r.val * s + u.val * 1) rowEnd = rowEnd := by
              dsimp only [rowEnd]; omega
            have hmin2 : min (rowBase + ck.val * (s * L) + r.val * s + (u.val + 1) * 1) rowEnd = rowEnd := by
              dsimp only [rowEnd]; omega
            rw [hmin1, hmin2]
            exact readsInOrder_of_noReads _ _ rowEnd noReads_nil
        have heq1 : rowBase + ck.val * (s * L) + r.val * s + s * 1 =
            rowBase + ck.val * (s * L) + (r.val + 1) * s := by ring
        rw [heq1] at hu
        exact readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
          (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
            (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
              (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
                (readsInOrder_append_le _ _ _ _ _ _ le_rfl (by omega)
                  (readsInOrder_of_noReads _ _ _ (mVecSet_noReads _ _ _)) hu)
                (readsInOrder_of_noReads _ _ _ (mVecMul_noReads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
              (readsInOrder_of_noReads _ _ _ (by split_ifs; exact mVecSub_noReads _ _ _ _ _ _ _; exact noReads_nil)))
            (readsInOrder_of_noReads _ _ _ (by split_ifs; exact mVecAdd_noReads _ _ _ _ _ _ _; exact noReads_nil)))
          (readsInOrder_of_noReads _ _ _ (mVecMul_noReads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      · simp only [hlt, ↓reduceIte]
        have hmin1 : min (rowBase + ck.val * (s * L) + r.val * s) rowEnd = rowEnd := by dsimp only [rowEnd]; omega
        have hmin2 : min (rowBase + ck.val * (s * L) + (r.val + 1) * s) rowEnd = rowEnd := by
          have : (r.val + 1) * s = r.val * s + s := by ring
          dsimp only [rowEnd]; omega
        rw [hmin1, hmin2]
        exact readsInOrder_of_noReads _ _ rowEnd noReads_nil
    have heq2 : rowBase + ck.val * (s * L) + L * s = rowBase + (ck.val + 1) * (s * L) := by ring
    rw [heq2] at hgroups
    exact readsInOrder_append_le _ _ _ _ _ _ le_rfl (by omega) hpow hgroups
  have hm1 : min rowBase rowEnd = rowBase := by dsimp only [rowEnd]; omega
  have hm2 : min (rowBase + K * (s * L)) rowEnd = rowEnd := by dsimp only [rowEnd]; omega
  rw [hm1, hm2] at hmain
  exact hmain

lemma c2ScanVRow_reads (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (hcover : n ≤ K * (s * L)) (i : Fin h) :
    ReadsInOrder (keyGrid h n) (c2ScanVRow h n s L K hs c i)
      (i.val * (2 * n + 1) + n) ((i.val + 1) * (2 * n + 1)) := by
  let vBase := i.val * (2 * n + 1) + n
  have hv0 : ReadsInOrder (s := s) (keyGrid h n)
      [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV2 s K).1 (prevV2 s K).2
        (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]
      vBase (vBase + 1) := by
    have hk : keyGrid h n (Sum.inr (i, ⟨0, by omega⟩)) = vBase := by simp [keyGrid, vBase]
    rw [← hk]
    exact readsInOrder_single (s := s) (keyGrid h n) (keyGrid_injective h n) _ _ _ _
  let rowBase := vBase + 1
  let rowEnd := rowBase + n
  have hmain : ReadsInOrder (keyGrid h n)
      ((List.finRange K).flatMap fun ck =>
        mVecSet (basePow s) (hBoundPow s K) vecOne ++
        (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r)
      (min rowBase rowEnd) (min (rowBase + K * (s * L)) rowEnd) := by
    refine readsInOrder_finRange_cap (keyGrid h n) K (s * L) rowBase rowEnd _ fun ck => ?_
    have hpow := readsInOrder_of_noReads (keyGrid h n)
      (mVecSet (basePow s) (hBoundPow s K) vecOne) (min (rowBase + ck.val * (s * L)) rowEnd)
      (mVecSet_noReads _ _ _)
    have hgroups : ReadsInOrder (keyGrid h n)
        ((List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r)
        (min (rowBase + ck.val * (s * L)) rowEnd)
        (min (rowBase + ck.val * (s * L) + L * s) rowEnd) := by
      refine readsInOrder_finRange_cap (keyGrid h n) L s (rowBase + ck.val * (s * L)) rowEnd _ fun r => ?_
      unfold c2VGroup
      by_cases hlt : ck.val * (s * L) + r.val * s < n
      · simp only [hlt, ↓reduceIte]
        have hu : ReadsInOrder (s := s) (keyGrid h n)
            ((List.finRange s).flatMap (c2VStep h n s L K i ck r))
            (min (rowBase + ck.val * (s * L) + r.val * s) rowEnd)
            (min (rowBase + ck.val * (s * L) + r.val * s + s * 1) rowEnd) := by
          refine readsInOrder_finRange_cap (keyGrid h n) s 1 (rowBase + ck.val * (s * L) + r.val * s) rowEnd _ fun u => ?_
          unfold c2VStep
          by_cases hj : ck.val * (s * L) + r.val * s + u.val < n
          · simp only [hj, ↓reduceDIte]
            have hk : keyGrid h n (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩)) =
                min (rowBase + ck.val * (s * L) + r.val * s + u.val * 1) rowEnd := by
              simp only [keyGrid, Sum.elim_inr, rowBase, vBase, rowEnd]; omega
            have h1 : min (rowBase + ck.val * (s * L) + r.val * s + (u.val + 1) * 1) rowEnd =
                keyGrid h n (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩)) + 1 := by
              simp only [keyGrid, Sum.elim_inr, rowBase, vBase, rowEnd]; omega
            have hr1 : ReadsInOrder (s := s) (keyGrid h n)
                [.rReadIn (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩))
                  (curIn2 s K).1 (curIn2 s K).2
                  (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)]
                (min (rowBase + ck.val * (s * L) + r.val * s + u.val * 1) rowEnd)
                (min (rowBase + ck.val * (s * L) + r.val * s + (u.val + 1) * 1) rowEnd) := by
              rw [← hk, h1]
              exact readsInOrder_single (s := s) (keyGrid h n) (keyGrid_injective h n) _ _ _ _
            exact readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
              (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
                (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl hr1
                  (readsInOrder_of_noReads _ _ _ (mCopyTrit_noReads _ _ _ _)))
                (readsInOrder_of_noReads _ _ _ (mSubTritInto_noReads _ _ _ _ _ _ _ _)))
              (readsInOrder_of_noReads _ _ _ (mCopyTrit_noReads _ _ _ _))
          · simp only [hj, ↓reduceDIte]
            have hmin1 : min (rowBase + ck.val * (s * L) + r.val * s + u.val * 1) rowEnd = rowEnd := by
              dsimp only [rowEnd]; omega
            have hmin2 : min (rowBase + ck.val * (s * L) + r.val * s + (u.val + 1) * 1) rowEnd = rowEnd := by
              dsimp only [rowEnd]; omega
            rw [hmin1, hmin2]
            exact readsInOrder_of_noReads _ _ rowEnd noReads_nil
        have heq1 : rowBase + ck.val * (s * L) + r.val * s + s * 1 =
            rowBase + ck.val * (s * L) + (r.val + 1) * s := by ring
        rw [heq1] at hu
        exact readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
          (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
            (readsInOrder_append_le _ _ _ _ _ _ (by omega) le_rfl
              (readsInOrder_append_le _ _ _ _ _ _ le_rfl (by omega)
                (readsInOrder_of_noReads _ _ _ (mVecSet_noReads _ _ _)) hu)
              (readsInOrder_of_noReads _ _ _ (mVecMul_noReads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
            (readsInOrder_of_noReads _ _ _ (mVecAdd_noReads _ _ _ _ _ _ _)))
          (readsInOrder_of_noReads _ _ _ (mVecMul_noReads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      · simp only [hlt, ↓reduceIte]
        have hmin1 : min (rowBase + ck.val * (s * L) + r.val * s) rowEnd = rowEnd := by dsimp only [rowEnd]; omega
        have hmin2 : min (rowBase + ck.val * (s * L) + (r.val + 1) * s) rowEnd = rowEnd := by
          have : (r.val + 1) * s = r.val * s + s := by ring
          dsimp only [rowEnd]; omega
        rw [hmin1, hmin2]
        exact readsInOrder_of_noReads _ _ rowEnd noReads_nil
    have heq2 : rowBase + ck.val * (s * L) + L * s = rowBase + (ck.val + 1) * (s * L) := by ring
    rw [heq2] at hgroups
    exact readsInOrder_append_le _ _ _ _ _ _ le_rfl (by omega) hpow hgroups
  have hm1 : min rowBase rowEnd = vBase + 1 := by dsimp only [rowBase, rowEnd]; omega
  have hm2 : min (rowBase + K * (s * L)) rowEnd = (i.val + 1) * (2 * n + 1) := by
    have : rowEnd = (i.val + 1) * (2 * n + 1) := by dsimp only [rowEnd, rowBase, vBase]; ring
    rw [← this]; dsimp only [rowEnd]; omega
  rw [hm1, hm2] at hmain
  exact readsInOrder_append_le _ _ _ vBase (vBase + 1) ((i.val + 1) * (2 * n + 1))
    (by omega) (by dsimp only [vBase]; nlinarith) hv0 hmain

lemma progCase2_reads (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (hcover : n ≤ K * (s * L)) :
    ReadsInOrder (keyGrid h n) (progCase2 h n s L K hs c) 0 (h * (2 * n + 1) + n) := by
  have hstart : NoReads (c2Startup h n s K) :=
    noReads_append _ _ (noReads_cons _ _ rfl noReads_nil)
      (noReads_of_forall _ fun ins hins => by
        simp only [List.mem_map] at hins
        rcases hins with ⟨_, _, rfl⟩; rfl)
  have hzero : NoReads (c2ZeroAccs h n s K) :=
    noReads_append _ _ (noReads_flatMap _ _ fun _ _ => mVecSet_noReads _ _ _)
      (noReads_flatMap _ _ fun _ _ => mVecSet_noReads _ _ _)
  have hrow0 : ReadsInOrder (keyGrid h n) (c2ScanHRow h n s L K hs c ⟨0, by omega⟩ false true) 0 n := by
    simpa using c2ScanHRow_reads h n s L K hs c hcover ⟨0, by omega⟩ false true
  have hstrips : ReadsInOrder (keyGrid h n)
      ((List.finRange h).flatMap (c2Strip h n s L K hs c)) n (n + h * (2 * n + 1)) := by
    refine readsInOrder_range_flatMap (keyGrid h n) h (2 * n + 1) n (c2Strip h n s L K hs c) fun i => ?_
    have hv := c2ScanVRow_reads h n s L K hs c hcover i
    have hsh := readsInOrder_of_noReads (keyGrid h n) (c2ShiftAcc h n s K) ((i.val + 1) * (2 * n + 1))
      (noReads_flatMap _ _ fun _ _ => noReads_append _ _ (mVecCopy_noReads _ _ _ _ _) (mVecSet_noReads _ _ _))
    have hh := c2ScanHRow_reads h n s L K hs c hcover i.succ true true
    have hch := readsInOrder_of_noReads (keyGrid h n) (c2CheckPrev h n s K) ((i.val + 1) * (2 * n + 1) + n)
      (noReads_flatMap _ _ fun _ _ => mVecCheckZero_noReads _ _ _ _)
    have heq1 : n + i.val * (2 * n + 1) = i.val * (2 * n + 1) + n := Nat.add_comm _ _
    have heq2 : n + (i.val + 1) * (2 * n + 1) = (i.val + 1) * (2 * n + 1) + n := Nat.add_comm _ _
    rw [heq1, heq2]
    exact readsInOrder_append_le _ _ _ _ _ _ (by nlinarith) le_rfl
      (readsInOrder_append_le _ _ _ _ _ _ (by nlinarith) (by omega)
        (readsInOrder_append_le _ _ _ _ _ _ (by nlinarith) le_rfl hv hsh) hh) hch
  have hcomm : n + h * (2 * n + 1) = h * (2 * n + 1) + n := Nat.add_comm _ _
  rw [hcomm] at hstrips
  unfold progCase2 c2Body
  exact readsInOrder_append_le _ _ _ 0 0 (h * (2 * n + 1) + n) le_rfl (Nat.zero_le _)
    (readsInOrder_of_noReads _ _ 0 hstart)
    (readsInOrder_append_le _ _ _ 0 n (h * (2 * n + 1) + n) (Nat.zero_le _) (by omega)
      (readsInOrder_append_le _ _ _ 0 0 n le_rfl (Nat.zero_le _)
        (readsInOrder_of_noReads _ _ 0 hzero) hrow0) hstrips)

lemma c2ScanHRow_len (h n s L K : ℕ) (hs : 0 < s) (c : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool) :
    (c2ScanHRow h n s L K hs c i doSubPrev doAddCur).length ≤
      2 * K * s + (n / s + 1) * (370 * s * s) := by
  unfold c2ScanHRow
  rw [length_finRange_flatMap_sum]
  have hsplit : ∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne ++
        (List.finRange L).flatMap fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r).length =
      (∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne).length) +
      ((List.finRange K).flatMap fun ck =>
        (List.finRange L).flatMap fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r).length := by
    rw [length_finRange_flatMap_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ck _ => List.length_append
  rw [hsplit]
  have h1 : ∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne).length ≤ 2 * K * s := by
    calc _ ≤ ∑ _ck : Fin K, (2 * s) := Finset.sum_le_sum fun _ _ => mVecSet_len _ _ _
      _ = K * (2 * s) := by simp [Finset.sum_const]
      _ = 2 * K * s := by ring
  have h2 : ((List.finRange K).flatMap fun ck =>
        (List.finRange L).flatMap fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r).length ≤
      (n / s + 1) * (370 * s * s) := by
    refine length_double_finRange_if_lt K L s n (370 * s * s) hs _ fun ck r => ?_
    unfold c2HGroup
    by_cases hlt : ck.val * (s * L) + r.val * s < n
    · simp only [hlt, ↓reduceIte, List.length_append]
      have hsq : s ≤ s * s := Nat.le_mul_self s
      refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (mVecSet_len _ _ _)
        (length_finRange_flatMap_le s 1 _ fun _ => by split_ifs <;> simp))
        (mVecMul_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (by split_ifs; exact mVecSub_len _ _ _ _ _ _ _; simp))
        (by split_ifs; exact mVecAdd_len _ _ _ _ _ _ _; simp))
        (mVecMul_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) (by nlinarith)
    · simp [hlt]
  omega

lemma c2ScanVRow_len (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (i : Fin h) :
    (c2ScanVRow h n s L K hs c i).length ≤ 1 + 2 * K * s + (n / s + 1) * (375 * s * s) := by
  unfold c2ScanVRow
  rw [List.length_append, List.length_cons, List.length_nil, length_finRange_flatMap_sum]
  have hsplit : ∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne ++
        (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r).length =
      (∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne).length) +
      ((List.finRange K).flatMap fun ck =>
        (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r).length := by
    rw [length_finRange_flatMap_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ck _ => List.length_append
  rw [hsplit]
  have h1 : ∑ ck : Fin K, (mVecSet (E := EGrid h n) (basePow s) (hBoundPow s K) vecOne).length ≤ 2 * K * s := by
    calc _ ≤ ∑ _ck : Fin K, (2 * s) := Finset.sum_le_sum fun _ _ => mVecSet_len _ _ _
      _ = K * (2 * s) := by simp [Finset.sum_const]
      _ = 2 * K * s := by ring
  have h2 : ((List.finRange K).flatMap fun ck =>
        (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r).length ≤
      (n / s + 1) * (375 * s * s) := by
    refine length_double_finRange_if_lt K L s n (375 * s * s) hs _ fun ck r => ?_
    unfold c2VGroup
    by_cases hlt : ck.val * (s * L) + r.val * s < n
    · simp only [hlt, ↓reduceIte, List.length_append]
      have hsq : s ≤ s * s := Nat.le_mul_self s
      refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (mVecSet_len _ _ _)
        (length_finRange_flatMap_le s 59 _ fun _ => by
          unfold c2VStep
          split_ifs
          · simp only [List.length_append, List.length_cons, List.length_nil, mCopyTrit, mSubTritInto_len]; omega
          · simp))
        (mVecMul_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (mVecAdd_len _ _ _ _ _ _ _))
        (mVecMul_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) (by nlinarith)
    · simp [hlt]
  omega

lemma progCase2_len (h n s L K : ℕ) (hs : 0 < s) (c : Vec s) (hKn : K ≤ n) (hsn : s ≤ n) :
    (progCase2 h n s L K hs c).length ≤ 1600 * (h + 1) * (n + 1) * s := by
  have hdiv : (n / s + 1) * s ≤ 2 * n := by
    have h1 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
    nlinarith
  have hns : (n / s + 1) * (s * s) ≤ 2 * n * s := by
    have : (n / s + 1) * (s * s) = ((n / s + 1) * s) * s := by ring
    rw [this]; exact Nat.mul_le_mul_right s hdiv
  have hKs : K * s ≤ n * s := Nat.mul_le_mul_right s hKn
  have hHlen : ∀ i b1 b2, (c2ScanHRow h n s L K hs c i b1 b2).length ≤ 750 * (n + 1) * s := fun i b1 b2 => by
    have h0 := c2ScanHRow_len h n s L K hs c i b1 b2
    have hmul : (n / s + 1) * (370 * s * s) = 370 * ((n / s + 1) * (s * s)) := by ring
    nlinarith
  have hVlen : ∀ i, (c2ScanVRow h n s L K hs c i).length ≤ 760 * (n + 1) * s := fun i => by
    have h0 := c2ScanVRow_len h n s L K hs c i
    have hmul : (n / s + 1) * (375 * s * s) = 375 * ((n / s + 1) * (s * s)) := by ring
    nlinarith
  have hsh : (c2ShiftAcc h n s K).length ≤ 4 * K * s := by
    unfold c2ShiftAcc
    have h0 : ((List.finRange K).flatMap fun ck =>
        mVecCopy (E := EGrid h n) (baseCur s K ck) (basePrev s ck) (hBoundCur s K ck) (hBoundPrev s K ck)
          (Or.inr (hDisjPrevCur s K ck ck)) ++
        mVecSet (baseCur s K ck) (hBoundCur s K ck) vecZero).length ≤ K * (4 * s) :=
      length_finRange_flatMap_le K (4 * s) _ fun ck => by
        rw [List.length_append]
        exact le_trans (Nat.add_le_add (mVecCopy_len _ _ _ _ _) (mVecSet_len _ _ _)) (by omega)
    nlinarith
  have hch : (c2CheckPrev h n s K).length ≤ 8 * K * s := by
    unfold c2CheckPrev
    have h0 : ((List.finRange K).flatMap fun ck =>
        mVecCheckZero (E := EGrid h n) (R2_ge9 s K) (basePrev s ck) (by unfold basePrev; omega)
          (hBoundPrev s K ck)).length ≤ K * (8 * s) :=
      length_finRange_flatMap_le K (8 * s) _ fun _ => mVecCheckZero_len _ _ _ _
    nlinarith
  have hza : (c2ZeroAccs h n s K).length ≤ 4 * K * s := by
    unfold c2ZeroAccs
    rw [List.length_append]
    have h1 := length_finRange_flatMap_le K (2 * s) (fun ck => mVecSet (E := EGrid h n) (basePrev s ck) (hBoundPrev s K ck) vecZero)
      fun _ => mVecSet_len _ _ _
    have h2 := length_finRange_flatMap_le K (2 * s) (fun ck => mVecSet (E := EGrid h n) (baseCur s K ck) (hBoundCur s K ck) vecZero)
      fun _ => mVecSet_len _ _ _
    nlinarith
  have hst : ((List.finRange h).flatMap (c2Strip h n s L K hs c)).length ≤ h * (1550 * (n + 1) * s) := by
    refine length_finRange_flatMap_le h (1550 * (n + 1) * s) _ fun i => ?_
    unfold c2Strip
    simp only [List.length_append]
    have := hVlen i; have := hHlen i.succ true true
    nlinarith
  unfold progCase2 c2Body
  simp only [List.length_append, c2Startup_len]
  have := hHlen ⟨0, by omega⟩ false true
  nlinarith

def c2HVec (h n s L K : ℕ) (xRel : EGrid h n → ZMod 3)
    (i : Fin (h + 1)) (ck : Fin K) (r : Fin L) : Vec s := fun u =>
  if hj : ck.val * (s * L) + r.val * s + u.val < n then
    xRel (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))
  else 0

def c2VDiffVec (h n s L K : ℕ) (xRel : EGrid h n → ZMod 3)
    (i : Fin h) (ck : Fin K) (r : Fin L) : Vec s := fun u =>
  if hj : ck.val * (s * L) + r.val * s + u.val < n then
    xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩)) -
    xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val, by omega⟩))
  else 0

lemma c2ScanHRow_spec {KF : Type} [Field KF] (h n s L K : ℕ) (hs : 0 < s)
    (e : Vec s ≃ KF) (c : Vec s)
    (he0 : e vecZero = 0) (he1 : e vecOne = 1)
    (heAdd : ∀ a b, e (vecAdd a b) = e a + e b)
    (heSub : ∀ a b, e (vecSub a b) = e a - e b)
    (heMul : ∀ a b, e (vecMul hs c a b) = e a * e b)
    (xRel : EGrid h n → ZMod 3) (α : Vec s)
    (i : Fin (h + 1)) (doSubPrev doAddCur : Bool)
    (p0 c0 : Fin K → KF) (st0 : Fin (R2 s K) → Bool)
    (hAlpha : holdsK e st0 baseAlpha (hBoundAlpha s K) (e α))
    (hPrev : ∀ ck : Fin K, holdsK e st0 (basePrev s ck) (hBoundPrev s K ck) (p0 ck))
    (hCur : ∀ ck : Fin K, holdsK e st0 (baseCur s K ck) (hBoundCur s K ck) (c0 ck)) :
    let st1 := execProg xRel α (c2ScanHRow h n s L K hs c i doSubPrev doAddCur) st0
    st1 (ok2 s K) = st0 (ok2 s K) ∧
    holdsK e st1 baseAlpha (hBoundAlpha s K) (e α) ∧
    (∀ ck : Fin K, holdsK e st1 (basePrev s ck) (hBoundPrev s K ck)
      (if doSubPrev then p0 ck - ∑ r : Fin L, e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val else p0 ck)) ∧
    (∀ ck : Fin K, holdsK e st1 (baseCur s K ck) (hBoundCur s K ck)
      (if doAddCur then c0 ck + ∑ r : Fin L, e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val else c0 ck)) := by
  let evalH (ck : Fin K) (m : ℕ) : KF :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m),
      e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val
  let Pck : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
    st (ok2 s K) = st0 (ok2 s K) ∧
    holdsK e st baseAlpha (hBoundAlpha s K) (e α) ∧
    (∀ ck : Fin K, holdsK e st (basePrev s ck) (hBoundPrev s K ck)
      (if ck.val < m ∧ doSubPrev then p0 ck - evalH ck L else p0 ck)) ∧
    (∀ ck : Fin K, holdsK e st (baseCur s K ck) (hBoundCur s K ck)
      (if ck.val < m ∧ doAddCur then c0 ck + evalH ck L else c0 ck))
  have hrunCk : Pck K (execProg xRel α (c2ScanHRow h n s L K hs c i doSubPrev doAddCur) st0) := by
    unfold c2ScanHRow
    refine execProg_finRange_flatMap xRel α K _ Pck st0
      ⟨rfl, hAlpha, fun ck => by simp [hPrev ck], fun ck => by simp [hCur ck]⟩
      (fun ck st hst => by
        rw [execProg_append]
        set stP := execProg xRel α (mVecSet (basePow s) (hBoundPow s K) vecOne) st
        have hSet1 := mVecSet_spec xRel α (basePow s) (hBoundPow s K) vecOne st
        have hstP_ok : stP (ok2 s K) = st0 (ok2 s K) := by
          dsimp only [stP]; rw [hSet1.2 _ (Or.inl (by dsimp only [ok2, basePow]; omega))]; exact hst.1
        have hstP_a : holdsK e stP baseAlpha (hBoundAlpha s K) (e α) :=
          holdsVec_pres st stP baseAlpha (hBoundAlpha s K) _ hst.2.1
            fun r _ h2 => hSet1.2 r (Or.inl (by unfold baseAlpha basePow at *; omega))
        have hstP_pow : holdsK e stP (basePow s) (hBoundPow s K) 1 := by
          rw [← he1]; exact holdsK_of_vec e stP _ _ vecOne hSet1.1
        have hstP_prev : ∀ ck' : Fin K, holdsK e stP (basePrev s ck') (hBoundPrev s K ck')
            (if ck'.val < ck.val ∧ doSubPrev then p0 ck' - evalH ck' L else p0 ck') := fun ck' =>
          holdsVec_pres st stP (basePrev s ck') (hBoundPrev s K ck') _ (hst.2.2.1 ck')
            fun r h1 _ => hSet1.2 r (Or.inr (by unfold basePrev basePow at *; omega))
        have hstP_cur : ∀ ck' : Fin K, holdsK e stP (baseCur s K ck') (hBoundCur s K ck')
            (if ck'.val < ck.val ∧ doAddCur then c0 ck' + evalH ck' L else c0 ck') := fun ck' =>
          holdsVec_pres st stP (baseCur s K ck') (hBoundCur s K ck') _ (hst.2.2.2 ck')
            fun r h1 _ => hSet1.2 r (Or.inr (by unfold baseCur basePow at *; omega))
        let Pr : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m sr =>
          sr (ok2 s K) = st0 (ok2 s K) ∧
          holdsK e sr baseAlpha (hBoundAlpha s K) (e α) ∧
          ((ck.val * (s * L) + m * s < n) → holdsK e sr (basePow s) (hBoundPow s K) ((e α) ^ m)) ∧
          holdsK e sr (basePrev s ck) (hBoundPrev s K ck) (if doSubPrev then p0 ck - evalH ck m else p0 ck) ∧
          holdsK e sr (baseCur s K ck) (hBoundCur s K ck) (if doAddCur then c0 ck + evalH ck m else c0 ck) ∧
          (∀ ck' : Fin K, ck' ≠ ck → holdsK e sr (basePrev s ck') (hBoundPrev s K ck')
            (if ck'.val < ck.val ∧ doSubPrev then p0 ck' - evalH ck' L else p0 ck')) ∧
          (∀ ck' : Fin K, ck' ≠ ck → holdsK e sr (baseCur s K ck') (hBoundCur s K ck')
            (if ck'.val < ck.val ∧ doAddCur then c0 ck' + evalH ck' L else c0 ck'))
        have hrunR := execProg_finRange_flatMap xRel α L
          (fun r => c2HGroup h n s L K hs c i doSubPrev doAddCur ck r) Pr stP
          ⟨hstP_ok, hstP_a, fun _ => by simpa using hstP_pow,
           by have := hstP_prev ck; simp [evalH] at this ⊢; exact this,
           by have := hstP_cur ck; simp [evalH] at this ⊢; exact this,
           fun ck' _ => hstP_prev ck', fun ck' _ => hstP_cur ck'⟩
          (fun r sr hsr => by
            have heval_step : evalH ck (r.val + 1) = evalH ck r.val + e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val := by
              dsimp only [evalH]
              have hfilt : Finset.univ.filter (fun r' : Fin L => r'.val < r.val + 1) =
                  insert r (Finset.univ.filter (fun r' : Fin L => r'.val < r.val)) := by
                ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              have hnot : r ∉ Finset.univ.filter (fun r' : Fin L => r'.val < r.val) := by simp
              rw [hfilt, Finset.sum_insert hnot, add_comm]
            unfold c2HGroup
            by_cases hlt : ck.val * (s * L) + r.val * s < n
            · simp only [hlt, ↓reduceIte, execProg_append]
              have hpow_r : holdsK e sr (basePow s) (hBoundPow s K) ((e α) ^ r.val) := hsr.2.2.1 hlt
              set s1 := execProg xRel α (mVecSet (baseGrp s) (hBoundGrp s K) vecZero) sr
              have h1 := mVecSet_spec xRel α (baseGrp s) (hBoundGrp s K) vecZero sr
              set s2 := execProg xRel α ((List.finRange s).flatMap fun u =>
                if hj : ck.val * (s * L) + r.val * s + u.val < n then
                  [.rReadIn (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))
                    (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).1
                    (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u).2 (vecPair_ne _ _ _ _ _)]
                else []) s1
              have h2 : holdsVec s2 (baseGrp s) (hBoundGrp s K) (c2HVec h n s L K xRel i ck r) ∧
                  ∀ reg : Fin (R2 s K), (reg.val < baseGrp s ∨ baseGrp s + 2 * s ≤ reg.val) → s2 reg = sr reg := by
                let Pu : ℕ → (Fin (R2 s K) → Bool) → Prop := fun mu su =>
                  (∀ u : Fin s, holdsTrit su (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u)
                    (if u.val < mu then c2HVec h n s L K xRel i ck r u else 0)) ∧
                  ∀ reg : Fin (R2 s K), (reg.val < baseGrp s ∨ baseGrp s + 2 * s ≤ reg.val) → su reg = sr reg
                have hrunU : Pu s s2 := by
                  unfold s2
                  refine execProg_finRange_flatMap xRel α s _ Pu s1
                    ⟨fun u => by simpa [vecZero] using h1.1 u, fun reg hreg => h1.2 reg hreg⟩
                    (fun u su hsu => by
                    by_cases hj : ck.val * (s * L) + r.val * s + u.val < n
                    · simp only [hj, ↓reduceDIte]
                      have hru := execProg_readIn_spec xRel α
                        (Sum.inl (i, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))
                        (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u) (vecPair_ne _ _ _ _ _) su
                      refine ⟨fun u' => ?_, fun reg hreg => ?_⟩
                      · by_cases hEq : u' = u
                        · subst hEq; simpa [c2HVec, hj] using hru.1
                        · have hd := vecPair_disj_coord (R2 s K) (baseGrp s) s (hBoundGrp s K) u' u hEq
                          have hcond : (u'.val < u.val + 1) ↔ (u'.val < u.val) := by
                            have : u'.val ≠ u.val := fun h => hEq (Fin.ext h); omega
                          simp only [hcond]
                          exact ⟨by rw [hru.2 _ hd.1 hd.2.1]; exact (hsu.1 u').1,
                                 by rw [hru.2 _ hd.2.2.1 hd.2.2.2]; exact (hsu.1 u').2⟩
                      · have ho := vecPair_ne_of_outside (R2 s K) (baseGrp s) s (hBoundGrp s K) u reg hreg
                        rw [hru.2 reg ho.1 ho.2, hsu.2 reg hreg]
                    · simp only [hj, ↓reduceDIte, execProg_nil]
                      refine ⟨fun u' => ?_, hsu.2⟩
                      by_cases hEq : u' = u
                      · subst hEq; simpa [c2HVec, hj] using hsu.1 u'
                      · have hcond : (u'.val < u.val + 1) ↔ (u'.val < u.val) := by
                          have : u'.val ≠ u.val := fun h => hEq (Fin.ext h); omega
                        simpa [hcond] using hsu.1 u')
                exact ⟨fun u => by simpa [u.isLt] using hrunU.1 u, hrunU.2⟩
              have hs2_pow : holdsK e s2 (basePow s) (hBoundPow s K) ((e α) ^ r.val) :=
                holdsVec_pres sr s2 (basePow s) (hBoundPow s K) _ hpow_r
                  fun reg _ hreg => h2.2 reg (Or.inl (by unfold basePow baseGrp at *; omega))
              have hs2_grp : holdsK e s2 (baseGrp s) (hBoundGrp s K) (e (c2HVec h n s L K xRel i ck r)) :=
                holdsK_of_vec e s2 _ _ _ h2.1
              set s3 := execProg xRel α (mVecMul hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
                _ _ _ _ _ _ _ _ _ (topPair2 s K) _ _ _ _ _) s2
              have h3 := mVecMul_spec xRel α hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
                (by unfold baseProd; omega) (by unfold baseGrp; omega) (by unfold basePow; omega) (by unfold baseMulAcc; omega)
                (hBoundProd s K) (hBoundGrp s K) (hBoundPow s K) (hBoundMulAcc s K)
                (Or.inl (by unfold baseMulAcc baseProd; omega))
                (Or.inr (by unfold baseGrp baseMulAcc; omega))
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseGrp]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseGrp]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                _ _ s2 hs2_grp hs2_pow
              have hs3_prod : holdsK e s3 (baseProd s) (hBoundProd s K)
                  (e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val) := by
                unfold holdsK; rw [← vecMul_symm hs c e heMul]; exact h3.1
              have hs3_pres : ∀ reg : Fin (R2 s K),
                  (reg.val = 0 ∨ (15 ≤ reg.val ∧ reg.val < baseGrp s) ∨ baseProd s + 2 * s ≤ reg.val) →
                  s3 reg = sr reg := fun reg hreg => by
                dsimp only [s3]
                have ht1 : reg ≠ (topPair2 s K).1 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                have ht2 : reg ≠ (topPair2 s K).2 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                have hr3 : reg.val = 0 ∨ (9 ≤ reg.val ∧ (reg.val < baseProd s ∨ baseProd s + 2 * s ≤ reg.val) ∧
                    (reg.val < baseMulAcc s ∨ baseMulAcc s + 2 * s ≤ reg.val)) := by
                  rcases hreg with h0 | ⟨h15, hltg⟩ | hge
                  · exact Or.inl h0
                  · exact Or.inr ⟨by omega, Or.inl (by unfold baseGrp baseProd at *; omega),
                      Or.inl (by unfold baseGrp baseMulAcc at *; omega)⟩
                  · exact Or.inr ⟨by unfold baseProd at hge; omega, Or.inr hge,
                      Or.inr (by unfold baseMulAcc baseProd at *; omega)⟩
                rw [h3.2 reg hr3 ht1 ht2]
                refine h2.2 reg ?_
                rcases hreg with h0 | ⟨_, hltg⟩ | hge
                · left; unfold baseGrp; omega
                · left; exact hltg
                · right; unfold baseGrp baseProd at *; omega
              set s4 := execProg xRel α (if doSubPrev then
                  mVecSub (R2_ge9 s K) (basePrev s ck) (baseProd s) _ _ _ _ else []) s3
              have h4 : holdsK e s4 (basePrev s ck) (hBoundPrev s K ck)
                    (if doSubPrev then p0 ck - evalH ck (r.val + 1) else p0 ck) ∧
                  ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ (6 ≤ reg.val ∧ (reg.val < basePrev s ck ∨ basePrev s ck + 2 * s ≤ reg.val))) →
                    s4 reg = s3 reg := by
                dsimp only [s4]
                cases doSubPrev with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, execProg_nil]
                  refine ⟨holdsVec_pres sr s3 _ _ _ (by simpa using hsr.2.2.2.1) fun reg h1 _ =>
                    hs3_pres reg (Or.inr (Or.inr (by unfold basePrev baseProd at *; omega))), fun _ _ => trivial⟩
                | true =>
                  simp only [↓reduceIte]
                  have hprev_s3 : holdsK e s3 (basePrev s ck) (hBoundPrev s K ck) (p0 ck - evalH ck r.val) :=
                    holdsVec_pres sr s3 _ _ _ (by simpa using hsr.2.2.2.1) fun reg h1 _ =>
                      hs3_pres reg (Or.inr (Or.inr (by unfold basePrev baseProd at *; omega)))
                  have hsub := mVecSub_spec xRel α (R2_ge9 s K) (basePrev s ck) (baseProd s)
                    (by unfold basePrev; omega) (by unfold baseProd; omega) (hBoundPrev s K ck) (hBoundProd s K)
                    (Or.inr (by unfold basePrev baseProd; omega)) _ _ s3 hprev_s3 hs3_prod
                  refine ⟨?_, hsub.2⟩
                  unfold holdsK
                  rw [heval_step, show p0 ck - (evalH ck r.val + e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val) =
                    (p0 ck - evalH ck r.val) - e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val by ring,
                    ← vecSub_symm e heSub]
                  exact hsub.1
              set s5 := execProg xRel α (if doAddCur then
                  mVecAdd (R2_ge9 s K) (baseCur s K ck) (baseProd s) _ _ _ _ else []) s4
              have h5 : holdsK e s5 (baseCur s K ck) (hBoundCur s K ck)
                    (if doAddCur then c0 ck + evalH ck (r.val + 1) else c0 ck) ∧
                  ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ (6 ≤ reg.val ∧ (reg.val < baseCur s K ck ∨ baseCur s K ck + 2 * s ≤ reg.val))) →
                    s5 reg = s4 reg := by
                dsimp only [s5]
                cases doAddCur with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, execProg_nil]
                  refine ⟨holdsVec_pres sr s4 _ _ _ (by simpa using hsr.2.2.2.2.1) fun reg h1 _ => by
                    have hpc := hDisjPrevCur s K ck ck
                    rw [h4.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, Or.inr (by omega)⟩),
                      hs3_pres reg (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))], fun _ _ => trivial⟩
                | true =>
                  simp only [↓reduceIte]
                  have hcur_s4 : holdsK e s4 (baseCur s K ck) (hBoundCur s K ck) (c0 ck + evalH ck r.val) :=
                    holdsVec_pres sr s4 _ _ _ (by simpa using hsr.2.2.2.2.1) fun reg h1 _ => by
                      have hpc := hDisjPrevCur s K ck ck
                      rw [h4.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, Or.inr (by omega)⟩),
                        hs3_pres reg (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))]
                  have hprod_s4 : holdsK e s4 (baseProd s) (hBoundProd s K)
                      (e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val) :=
                    holdsVec_pres s3 s4 _ _ _ hs3_prod fun reg h1 h2' =>
                      h4.2 reg (Or.inr ⟨by unfold baseProd at h1; omega, Or.inl (by unfold basePrev baseProd at *; omega)⟩)
                  have hadd := mVecAdd_spec xRel α (R2_ge9 s K) (baseCur s K ck) (baseProd s)
                    (by unfold baseCur; omega) (by unfold baseProd; omega) (hBoundCur s K ck) (hBoundProd s K)
                    (Or.inr (by unfold baseCur baseProd; omega)) _ _ s4 hcur_s4 hprod_s4
                  refine ⟨?_, hadd.2⟩
                  unfold holdsK
                  rw [heval_step, show c0 ck + (evalH ck r.val + e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val) =
                    (c0 ck + evalH ck r.val) + e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val by ring,
                    ← vecAdd_symm e heAdd]
                  exact hadd.1
              have hs5_pow : holdsK e s5 (basePow s) (hBoundPow s K) ((e α) ^ r.val) :=
                holdsVec_pres sr s5 _ _ _ hpow_r fun reg h1 h2' => by
                  rw [h5.2 reg (Or.inr ⟨by unfold basePow at h1; omega, Or.inl (by unfold basePow baseCur at *; omega)⟩),
                    h4.2 reg (Or.inr ⟨by unfold basePow at h1; omega, Or.inl (by unfold basePow basePrev at *; omega)⟩),
                    hs3_pres reg (Or.inr (Or.inl ⟨by unfold basePow at h1; omega, by unfold basePow baseGrp at *; omega⟩))]
              have hs5_a : holdsK e s5 baseAlpha (hBoundAlpha s K) (e α) :=
                holdsVec_pres sr s5 _ _ _ hsr.2.1 fun reg h1 h2' => by
                  rw [h5.2 reg (Or.inr ⟨by unfold baseAlpha at h1; omega, Or.inl (by unfold baseAlpha baseCur at *; omega)⟩),
                    h4.2 reg (Or.inr ⟨by unfold baseAlpha at h1; omega, Or.inl (by unfold baseAlpha basePrev at *; omega)⟩),
                    hs3_pres reg (Or.inr (Or.inl ⟨by unfold baseAlpha at h1; omega, by unfold baseAlpha baseGrp at *; omega⟩))]
              have h6 := mVecMul_spec xRel α hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
                (by unfold basePow; omega) (by unfold basePow; omega) (by unfold baseAlpha; omega) (by unfold baseMulAcc; omega)
                (hBoundPow s K) (hBoundPow s K) (hBoundAlpha s K) (hBoundMulAcc s K)
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (Or.inr (by unfold baseAlpha baseMulAcc; omega))
                (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseAlpha]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseAlpha]; omega))
                _ _ s5 hs5_pow hs5_a
              have hs6_pres : ∀ reg : Fin (R2 s K),
                  (reg.val = 0 ∨ (15 ≤ reg.val ∧ reg.val < basePow s) ∨ baseProd s + 2 * s ≤ reg.val) →
                  execProg xRel α (mVecMul hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
                    _ _ _ _ _ _ _ _ _ (topPair2 s K) _ _ _ _ _) s5 reg = s5 reg := fun reg hreg => by
                have ht1 : reg ≠ (topPair2 s K).1 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                have ht2 : reg ≠ (topPair2 s K).2 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                refine h6.2 reg ?_ ht1 ht2
                rcases hreg with h0 | ⟨h15, hltp⟩ | hge
                · exact Or.inl h0
                · exact Or.inr ⟨by omega, Or.inl hltp, Or.inl (by unfold basePow baseMulAcc at *; omega)⟩
                · exact Or.inr ⟨by unfold baseProd at hge; omega, Or.inr (by unfold basePow baseProd at *; omega),
                    Or.inr (by unfold baseMulAcc baseProd at *; omega)⟩
              refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, fun ck' hne => ?_, fun ck' hne => ?_⟩
              · rw [hs6_pres (ok2 s K) (Or.inl rfl), h5.2 (ok2 s K) (Or.inl rfl),
                  h4.2 (ok2 s K) (Or.inl rfl), hs3_pres (ok2 s K) (Or.inl rfl), hsr.1]
              · exact holdsVec_pres s5 _ _ _ _ hs5_a fun reg h1 h2' =>
                  hs6_pres reg (Or.inr (Or.inl ⟨by unfold baseAlpha at h1; omega, by unfold baseAlpha basePow at *; omega⟩))
              · unfold holdsK; rw [pow_succ, ← vecMul_symm hs c e heMul]; exact h6.1
              · exact holdsVec_pres s4 _ _ _ _ h4.1 fun reg h1 h2' => by
                  have hpc := hDisjPrevCur s K ck ck
                  rw [hs6_pres reg (Or.inr (Or.inr (by unfold basePrev baseProd at *; omega))),
                    h5.2 reg (Or.inr ⟨by unfold basePrev at h1; omega, Or.inl (by omega)⟩)]
              · exact holdsVec_pres s5 _ _ _ _ h5.1 fun reg h1 _ =>
                  hs6_pres reg (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))
              · exact holdsVec_pres sr _ _ _ _ (hsr.2.2.2.2.2.1 ck' hne) fun reg h1 h2' => by
                  have hd := hDisjPrev_ne s K ck' ck hne
                  have hpc := hDisjPrevCur s K ck' ck
                  rw [hs6_pres reg (Or.inr (Or.inr (by unfold basePrev baseProd at *; omega))),
                    h5.2 reg (Or.inr ⟨by unfold basePrev at h1; omega, Or.inl (by omega)⟩),
                    h4.2 reg (Or.inr ⟨by unfold basePrev at h1; omega, by omega⟩),
                    hs3_pres reg (Or.inr (Or.inr (by unfold basePrev baseProd at *; omega)))]
              · exact holdsVec_pres sr _ _ _ _ (hsr.2.2.2.2.2.2 ck' hne) fun reg h1 h2' => by
                  have hd := hDisjCur_ne s K ck' ck hne
                  have hpc := hDisjPrevCur s K ck ck'
                  rw [hs6_pres reg (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega))),
                    h5.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, by omega⟩),
                    h4.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, Or.inr (by omega)⟩),
                    hs3_pres reg (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))]
            · simp only [hlt, ↓reduceIte, execProg_nil]
              have hzero_vec : c2HVec h n s L K xRel i ck r = vecZero := by
                funext u; unfold c2HVec vecZero
                have : ¬ (ck.val * (s * L) + r.val * s + u.val < n) := by omega
                simp [this]
              have heval_eq : evalH ck (r.val + 1) = evalH ck r.val := by
                rw [heval_step, hzero_vec, he0, zero_mul, add_zero]
              refine ⟨hsr.1, hsr.2.1, fun hlt' => by have : (r.val + 1) * s = r.val * s + s := (by ring); omega,
                ?_, ?_, hsr.2.2.2.2.2.1, hsr.2.2.2.2.2.2⟩
              · rw [heval_eq]; exact hsr.2.2.2.1
              · rw [heval_eq]; exact hsr.2.2.2.2.1)
        refine ⟨hrunR.1, hrunR.2.1, fun ck' => ?_, fun ck' => ?_⟩
        · by_cases hEq : ck' = ck
          · subst hEq; simpa using hrunR.2.2.2.1
          · have hcond : (ck'.val < ck.val + 1) ↔ (ck'.val < ck.val) := by
              have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega
            simpa [hcond] using hrunR.2.2.2.2.2.1 ck' hEq
        · by_cases hEq : ck' = ck
          · subst hEq; simpa using hrunR.2.2.2.2.1
          · have hcond : (ck'.val < ck.val + 1) ↔ (ck'.val < ck.val) := by
              have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega
            simpa [hcond] using hrunR.2.2.2.2.2.2 ck' hEq)
  have heval_all : ∀ ck : Fin K, evalH ck L = ∑ r : Fin L, e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val := fun ck => by
    dsimp only [evalH]
    have hfilt : Finset.univ.filter (fun r : Fin L => r.val < L) = Finset.univ := by ext r; simp
    rw [hfilt]
  refine ⟨hrunCk.1, hrunCk.2.1, fun ck => ?_, fun ck => ?_⟩
  · simpa [ck.isLt, heval_all ck] using hrunCk.2.2.1 ck
  · simpa [ck.isLt, heval_all ck] using hrunCk.2.2.2 ck

lemma c2VStep_spec {h n s K : ℕ} (xRel : EGrid h n → ZMod 3) (α : Vec s)
    (e_next : EGrid h n) (vp : Fin (R2 s K) × Fin (R2 s K))
    (hvp1 : 15 ≤ vp.1.val) (hvp2 : 15 ≤ vp.2.val) (hvpne : vp.1 ≠ vp.2)
    (prevVal : ZMod 3) (su : Fin (R2 s K) → Bool) (hprev : holdsTrit su (prevV2 s K) prevVal)
    (h1 : (curIn2 s K).1 ≠ (curIn2 s K).2)
    (h2 : (curIn2 s K).1 ≠ vp.1) (h3 : (curIn2 s K).2 ≠ vp.2)
    (h4 : 6 ≤ vp.1.val) (h5 : 6 ≤ vp.2.val)
    (h6 : 6 ≤ (prevV2 s K).1.val) (h7 : 6 ≤ (prevV2 s K).2.val)
    (h8 : (prevV2 s K).1 ≠ (prevV2 s K).2)
    (h9 : (curIn2 s K).1 ≠ (prevV2 s K).1) (h10 : (curIn2 s K).2 ≠ (prevV2 s K).2) :
    let su' := execProg xRel α
      ([.rReadIn e_next (curIn2 s K).1 (curIn2 s K).2 h1] ++
       mCopyTrit (curIn2 s K) vp h2 h3 ++
       mSubTritInto (R2_ge9 s K) vp (prevV2 s K) h4 h5 h6 h7 h8 ++
       mCopyTrit (curIn2 s K) (prevV2 s K) h9 h10) su
    holdsTrit su' vp (xRel e_next - prevVal) ∧
    holdsTrit su' (prevV2 s K) (xRel e_next) ∧
    ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ 15 ≤ reg.val) → reg ≠ vp.1 → reg ≠ vp.2 → su' reg = su reg := by
  dsimp only
  simp only [execProg_append]
  set su1 := execProg xRel α [.rReadIn e_next (curIn2 s K).1 (curIn2 s K).2 h1] su
  have hu1 := execProg_readIn_spec xRel α e_next (curIn2 s K) h1 su
  have hsu1_prev : holdsTrit su1 (prevV2 s K) prevVal :=
    ⟨by dsimp only [su1]; rw [hu1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, curIn2, mkPair] at this; omega)]; exact hprev.1,
     by dsimp only [su1]; rw [hu1.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, curIn2, mkPair] at this; omega)]; exact hprev.2⟩
  set su2 := execProg xRel α (mCopyTrit (curIn2 s K) vp h2 h3) su1
  have hu2 := mCopyTrit_spec xRel α (curIn2 s K) vp h2 h3 hvpne
    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
    (xRel e_next) su1 hu1.1
  have hsu2_prev : holdsTrit su2 (prevV2 s K) prevVal :=
    ⟨by dsimp only [su2]; rw [hu2.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]; exact hsu1_prev.1,
     by dsimp only [su2]; rw [hu2.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]; exact hsu1_prev.2⟩
  have hsu2_cur : holdsTrit su2 (curIn2 s K) (xRel e_next) :=
    ⟨by dsimp only [su2]; rw [hu2.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)]; exact hu1.1.1,
     by dsimp only [su2]; rw [hu2.2 _ (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)]; exact hu1.1.2⟩
  set su3 := execProg xRel α (mSubTritInto (R2_ge9 s K) vp (prevV2 s K) h4 h5 h6 h7 h8) su2
  have hu3 := mSubTritInto_spec xRel α (R2_ge9 s K) vp (prevV2 s K) h4 h5 h6 h7 hvpne h8
    ⟨by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega,
     by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega,
     by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega,
     by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega⟩
    (xRel e_next) prevVal su2 hu2.1 hsu2_prev
  have hsu3_cur : holdsTrit su3 (curIn2 s K) (xRel e_next) :=
    ⟨by dsimp only [su3]; rw [hu3.2 _ (Or.inr (by dsimp only [curIn2, mkPair]; omega))
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)]; exact hsu2_cur.1,
     by dsimp only [su3]; rw [hu3.2 _ (Or.inr (by dsimp only [curIn2, mkPair]; omega))
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)]; exact hsu2_cur.2⟩
  have hu4 := mCopyTrit_spec xRel α (curIn2 s K) (prevV2 s K) h9 h10 h8
    (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, prevV2, mkPair] at this; omega)
    (xRel e_next) su3 hsu3_cur
  refine ⟨⟨?_, ?_⟩, hu4.1, fun reg hreg hv1 hv2 => ?_⟩
  · rw [hu4.2 vp.1 (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]; exact hu3.1.1
  · rw [hu4.2 vp.2 (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]; exact hu3.1.2
  · rw [hu4.2 reg (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega)]
    dsimp only [su3]
    rw [hu3.2 reg (by rcases hreg with h0 | h15; exact Or.inl h0; exact Or.inr (by omega)) hv1 hv2]
    dsimp only [su2]
    rw [hu2.2 reg hv1 hv2]
    dsimp only [su1]
    exact hu1.2 reg (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [curIn2, mkPair] at this; omega)

lemma c2VStep_spec_lt {h n s L K : ℕ} (xRel : EGrid h n → ZMod 3) (α : Vec s)
    (i : Fin h) (ck : Fin K) (r : Fin L) (u : Fin s)
    (hj : ck.val * (s * L) + r.val * s + u.val < n)
    (su : Fin (R2 s K) → Bool)
    (hprev : holdsTrit su (prevV2 s K) (xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val, by omega⟩)))) :
    let su' := execProg xRel α (c2VStep h n s L K i ck r u) su
    let vp := vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u
    holdsTrit su' vp
      (xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩)) -
       xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val, by omega⟩))) ∧
    holdsTrit su' (prevV2 s K)
      (xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩))) ∧
    ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ 15 ≤ reg.val) → reg ≠ vp.1 → reg ≠ vp.2 → su' reg = su reg := by
  dsimp only
  unfold c2VStep
  simp only [hj, ↓reduceDIte]
  exact c2VStep_spec xRel α
    (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩))
    (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u)
    (by dsimp only [vecPair, mkPair, baseGrp]; omega)
    (by dsimp only [vecPair, mkPair, baseGrp]; omega)
    (vecPair_ne _ _ _ _ _)
    (xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val, by omega⟩)))
    su hprev _ _ _ _ _ _ _ _ _ _

lemma c2ScanVRow_spec {KF : Type} [Field KF] (h n s L K : ℕ) (hs : 0 < s)
    (_hcover : n ≤ K * (s * L))
    (e : Vec s ≃ KF) (c : Vec s)
    (he0 : e vecZero = 0) (he1 : e vecOne = 1)
    (heAdd : ∀ a b, e (vecAdd a b) = e a + e b)
    (heMul : ∀ a b, e (vecMul hs c a b) = e a * e b)
    (xRel : EGrid h n → ZMod 3) (α : Vec s) (i : Fin h)
    (c0 : Fin K → KF) (st0 : Fin (R2 s K) → Bool)
    (hAlpha : holdsK e st0 baseAlpha (hBoundAlpha s K) (e α))
    (hCur : ∀ ck : Fin K, holdsK e st0 (baseCur s K ck) (hBoundCur s K ck) (c0 ck)) :
    let st1 := execProg xRel α (c2ScanVRow h n s L K hs c i) st0
    st1 (ok2 s K) = st0 (ok2 s K) ∧
    holdsK e st1 baseAlpha (hBoundAlpha s K) (e α) ∧
    (∀ ck : Fin K, holdsK e st1 (baseCur s K ck) (hBoundCur s K ck)
      (c0 ck + ∑ r : Fin L, e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val)) := by
  let evalV (ck : Fin K) (m : ℕ) : KF :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m),
      e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val
  unfold c2ScanVRow
  rw [execProg_append]
  set stA := execProg xRel α [.rReadIn (Sum.inr (i, ⟨0, by omega⟩)) (prevV2 s K).1 (prevV2 s K).2 _] st0
  have hA := execProg_readIn_spec xRel α (Sum.inr (i, ⟨0, by omega⟩)) (prevV2 s K)
    (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair] at this; omega) st0
  have hstA_ok : stA (ok2 s K) = st0 (ok2 s K) :=
    hA.2 (ok2 s K) (by intro heq; have := congrArg Fin.val heq; dsimp only [ok2, prevV2, mkPair] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp only [ok2, prevV2, mkPair] at this; omega)
  have hstA_a : holdsK e stA baseAlpha (hBoundAlpha s K) (e α) :=
    holdsVec_pres st0 stA baseAlpha (hBoundAlpha s K) _ hAlpha fun reg h1 _ =>
      hA.2 reg (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair, baseAlpha] at this h1; omega)
        (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair, baseAlpha] at this h1; omega)
  have hstA_cur : ∀ ck : Fin K, holdsK e stA (baseCur s K ck) (hBoundCur s K ck) (c0 ck) := fun ck =>
    holdsVec_pres st0 stA (baseCur s K ck) (hBoundCur s K ck) _ (hCur ck) fun reg h1 _ =>
      hA.2 reg (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair, baseCur] at this h1; omega)
        (by intro heq; have := congrArg Fin.val heq; dsimp only [prevV2, mkPair, baseCur] at this h1; omega)
  let Pck : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
    st (ok2 s K) = st0 (ok2 s K) ∧
    holdsK e st baseAlpha (hBoundAlpha s K) (e α) ∧
    holdsTrit st (prevV2 s K) (xRel (Sum.inr (i, ⟨min (m * (s * L)) n, by omega⟩))) ∧
    ∀ ck : Fin K, holdsK e st (baseCur s K ck) (hBoundCur s K ck)
      (if ck.val < m then c0 ck + evalV ck L else c0 ck)
  have hrunCk : Pck K (execProg xRel α ((List.finRange K).flatMap fun ck =>
      mVecSet (basePow s) (hBoundPow s K) vecOne ++
      (List.finRange L).flatMap fun r => c2VGroup h n s L K hs c i ck r) stA) := by
    refine execProg_finRange_flatMap xRel α K _ Pck stA
      ⟨hstA_ok, hstA_a, by
        have h0 : (⟨min (0 * (s * L)) n, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
        rw [h0]; exact hA.1, fun ck => by simp [hstA_cur ck]⟩
      (fun ck st hst => by
        rw [execProg_append]
        set stP := execProg xRel α (mVecSet (basePow s) (hBoundPow s K) vecOne) st
        have hSet1 := mVecSet_spec xRel α (basePow s) (hBoundPow s K) vecOne st
        have hstP_ok : stP (ok2 s K) = st0 (ok2 s K) := by
          dsimp only [stP]; rw [hSet1.2 _ (Or.inl (by dsimp only [ok2, basePow]; omega))]; exact hst.1
        have hstP_a : holdsK e stP baseAlpha (hBoundAlpha s K) (e α) :=
          holdsVec_pres st stP baseAlpha (hBoundAlpha s K) _ hst.2.1
            fun r _ h2 => hSet1.2 r (Or.inl (by unfold baseAlpha basePow at *; omega))
        have hstP_pow : holdsK e stP (basePow s) (hBoundPow s K) 1 := by
          rw [← he1]; exact holdsK_of_vec e stP _ _ vecOne hSet1.1
        have hstP_prev : holdsTrit stP (prevV2 s K) (xRel (Sum.inr (i, ⟨min (ck.val * (s * L)) n, by omega⟩))) :=
          ⟨by dsimp only [stP]; rw [hSet1.2 _ (Or.inl (by dsimp only [prevV2, mkPair, basePow]; omega))]; exact hst.2.2.1.1,
           by dsimp only [stP]; rw [hSet1.2 _ (Or.inl (by dsimp only [prevV2, mkPair, basePow]; omega))]; exact hst.2.2.1.2⟩
        have hstP_cur : ∀ ck' : Fin K, holdsK e stP (baseCur s K ck') (hBoundCur s K ck')
            (if ck'.val < ck.val then c0 ck' + evalV ck' L else c0 ck') := fun ck' =>
          holdsVec_pres st stP (baseCur s K ck') (hBoundCur s K ck') _ (hst.2.2.2 ck')
            fun r h1 _ => hSet1.2 r (Or.inr (by unfold baseCur basePow at *; omega))
        let Pr : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m sr =>
          sr (ok2 s K) = st0 (ok2 s K) ∧
          holdsK e sr baseAlpha (hBoundAlpha s K) (e α) ∧
          holdsTrit sr (prevV2 s K) (xRel (Sum.inr (i, ⟨min (ck.val * (s * L) + m * s) n, by omega⟩))) ∧
          ((ck.val * (s * L) + m * s < n) → holdsK e sr (basePow s) (hBoundPow s K) ((e α) ^ m)) ∧
          holdsK e sr (baseCur s K ck) (hBoundCur s K ck) (c0 ck + evalV ck m) ∧
          (∀ ck' : Fin K, ck' ≠ ck → holdsK e sr (baseCur s K ck') (hBoundCur s K ck')
            (if ck'.val < ck.val then c0 ck' + evalV ck' L else c0 ck'))
        have hrunR := execProg_finRange_flatMap xRel α L
          (fun r => c2VGroup h n s L K hs c i ck r) Pr stP
          ⟨hstP_ok, hstP_a, by simpa using hstP_prev, fun _ => by simpa using hstP_pow,
           by have := hstP_cur ck; simp [evalV] at this ⊢; exact this,
           fun ck' _ => hstP_cur ck'⟩
          (fun r sr hsr => by
            have heval_step : evalV ck (r.val + 1) = evalV ck r.val + e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val := by
              dsimp only [evalV]
              have hfilt : Finset.univ.filter (fun r' : Fin L => r'.val < r.val + 1) =
                  insert r (Finset.univ.filter (fun r' : Fin L => r'.val < r.val)) := by
                ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              have hnot : r ∉ Finset.univ.filter (fun r' : Fin L => r'.val < r.val) := by simp
              rw [hfilt, Finset.sum_insert hnot, add_comm]
            unfold c2VGroup
            by_cases hlt : ck.val * (s * L) + r.val * s < n
            · simp only [hlt, ↓reduceIte, execProg_append]
              have hpow_r : holdsK e sr (basePow s) (hBoundPow s K) ((e α) ^ r.val) := hsr.2.2.2.1 hlt
              set s1 := execProg xRel α (mVecSet (baseGrp s) (hBoundGrp s K) vecZero) sr
              have h1 := mVecSet_spec xRel α (baseGrp s) (hBoundGrp s K) vecZero sr
              have hs1_prev : holdsTrit s1 (prevV2 s K)
                  (xRel (Sum.inr (i, ⟨min (ck.val * (s * L) + r.val * s) n, by omega⟩))) :=
                ⟨by dsimp only [s1]; rw [h1.2 _ (Or.inl (by dsimp only [prevV2, mkPair, baseGrp]; omega))]; exact hsr.2.2.1.1,
                 by dsimp only [s1]; rw [h1.2 _ (Or.inl (by dsimp only [prevV2, mkPair, baseGrp]; omega))]; exact hsr.2.2.1.2⟩
              set s2 := execProg xRel α ((List.finRange s).flatMap (c2VStep h n s L K i ck r)) s1
              have h2 : holdsVec s2 (baseGrp s) (hBoundGrp s K) (c2VDiffVec h n s L K xRel i ck r) ∧
                  holdsTrit s2 (prevV2 s K)
                    (xRel (Sum.inr (i, ⟨min (ck.val * (s * L) + (r.val + 1) * s) n, by omega⟩))) ∧
                  ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ (15 ≤ reg.val ∧ (reg.val < baseGrp s ∨ baseGrp s + 2 * s ≤ reg.val))) →
                    s2 reg = sr reg := by
                let Pu : ℕ → (Fin (R2 s K) → Bool) → Prop := fun mu su =>
                  (∀ u : Fin s, holdsTrit su (vecPair (R2 s K) (baseGrp s) s (hBoundGrp s K) u)
                    (if u.val < mu then c2VDiffVec h n s L K xRel i ck r u else 0)) ∧
                  holdsTrit su (prevV2 s K) (xRel (Sum.inr (i, ⟨min (ck.val * (s * L) + r.val * s + mu) n, by omega⟩))) ∧
                  ∀ reg : Fin (R2 s K), (reg.val = 0 ∨ (15 ≤ reg.val ∧ (reg.val < baseGrp s ∨ baseGrp s + 2 * s ≤ reg.val))) →
                    su reg = sr reg
                have hrunU : Pu s s2 := by
                  unfold s2
                  refine execProg_finRange_flatMap xRel α s _ Pu s1
                    ⟨fun u => by simpa [vecZero] using h1.1 u, by simpa using hs1_prev,
                     fun reg hreg => h1.2 reg (by rcases hreg with h0 | ⟨_, ho⟩; left; unfold baseGrp; omega; exact ho)⟩
                    (fun u su hsu => by
                    by_cases hj : ck.val * (s * L) + r.val * s + u.val < n
                    · have hprev_u : holdsTrit su (prevV2 s K)
                          (xRel (Sum.inr (i, ⟨ck.val * (s * L) + r.val * s + u.val, by omega⟩))) := by
                        have := hsu.2.1
                        have hmin : min (ck.val * (s * L) + r.val * s + u.val) n = ck.val * (s * L) + r.val * s + u.val := by omega
                        simpa [hmin] using this
                      have hstU := c2VStep_spec_lt xRel α i ck r u hj su hprev_u
                      refine ⟨fun u' => ?_, ?_, fun reg hreg => ?_⟩
                      · by_cases hEq : u' = u
                        · subst hEq
                          simp only [Nat.lt_succ_self, ↓reduceIte, c2VDiffVec, hj, ↓reduceDIte]
                          exact hstU.1
                        · have hd := vecPair_disj_coord (R2 s K) (baseGrp s) s (hBoundGrp s K) u' u hEq
                          have hcond : (u'.val < u.val + 1) ↔ (u'.val < u.val) := by
                            have : u'.val ≠ u.val := fun h => hEq (Fin.ext h); omega
                          simp only [hcond]
                          exact ⟨by rw [hstU.2.2 _ (Or.inr (by dsimp only [vecPair, mkPair, baseGrp]; omega)) hd.1 hd.2.1]; exact (hsu.1 u').1,
                                 by rw [hstU.2.2 _ (Or.inr (by dsimp only [vecPair, mkPair, baseGrp]; omega)) hd.2.2.1 hd.2.2.2]; exact (hsu.1 u').2⟩
                      · have hmin : min (ck.val * (s * L) + r.val * s + (u.val + 1)) n = ck.val * (s * L) + r.val * s + u.val + 1 := by omega
                        have hfin : (⟨min (ck.val * (s * L) + r.val * s + (u.val + 1)) n, by omega⟩ : Fin (n + 1)) =
                            ⟨ck.val * (s * L) + r.val * s + u.val + 1, by omega⟩ := Fin.ext hmin
                        rw [hfin]; exact hstU.2.1
                      · have hrout : reg.val < baseGrp s ∨ baseGrp s + 2 * s ≤ reg.val := by
                          rcases hreg with h0 | ⟨_, ho⟩; left; unfold baseGrp; omega; exact ho
                        have ho := vecPair_ne_of_outside (R2 s K) (baseGrp s) s (hBoundGrp s K) u reg hrout
                        rw [hstU.2.2 reg (by rcases hreg with h0 | ⟨h15, _⟩; exact Or.inl h0; exact Or.inr h15) ho.1 ho.2,
                          hsu.2.2 reg hreg]
                    · have hnil : c2VStep h n s L K i ck r u = [] := by unfold c2VStep; simp [hj]
                      rw [hnil, execProg_nil]
                      have hmin : min (ck.val * (s * L) + r.val * s + (u.val + 1)) n =
                          min (ck.val * (s * L) + r.val * s + u.val) n := by omega
                      refine ⟨fun u' => ?_, by simpa [hmin] using hsu.2.1, hsu.2.2⟩
                      by_cases hEq : u' = u
                      · subst hEq; simpa [c2VDiffVec, hj] using hsu.1 u'
                      · have hcond : (u'.val < u.val + 1) ↔ (u'.val < u.val) := by
                          have : u'.val ≠ u.val := fun h => hEq (Fin.ext h); omega
                        simpa [hcond] using hsu.1 u')
                have heq_s : ck.val * (s * L) + r.val * s + s = ck.val * (s * L) + (r.val + 1) * s := by ring
                exact ⟨fun u => by simpa [u.isLt] using hrunU.1 u,
                  by simpa [heq_s] using hrunU.2.1, hrunU.2.2⟩
              have hs2_pow : holdsK e s2 (basePow s) (hBoundPow s K) ((e α) ^ r.val) :=
                holdsVec_pres sr s2 (basePow s) (hBoundPow s K) _ hpow_r
                  fun reg h1 h2' => h2.2.2 reg (Or.inr ⟨by unfold basePow at h1; omega, Or.inl (by unfold basePow baseGrp at *; omega)⟩)
              have hs2_grp : holdsK e s2 (baseGrp s) (hBoundGrp s K) (e (c2VDiffVec h n s L K xRel i ck r)) :=
                holdsK_of_vec e s2 _ _ _ h2.1
              set s3 := execProg xRel α (mVecMul hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
                _ _ _ _ _ _ _ _ _ (topPair2 s K) _ _ _ _ _) s2
              have h3 := mVecMul_spec xRel α hs c (R2_ge9 s K) (baseProd s) (baseGrp s) (basePow s) (baseMulAcc s)
                (by unfold baseProd; omega) (by unfold baseGrp; omega) (by unfold basePow; omega) (by unfold baseMulAcc; omega)
                (hBoundProd s K) (hBoundGrp s K) (hBoundPow s K) (hBoundMulAcc s K)
                (Or.inl (by unfold baseMulAcc baseProd; omega))
                (Or.inr (by unfold baseGrp baseMulAcc; omega))
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseGrp]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseGrp]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                _ _ s2 hs2_grp hs2_pow
              have hs3_prod : holdsK e s3 (baseProd s) (hBoundProd s K)
                  (e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val) := by
                unfold holdsK; rw [← vecMul_symm hs c e heMul]; exact h3.1
              have hs3_pres2 : ∀ reg : Fin (R2 s K),
                  (reg.val = 0 ∨ (9 ≤ reg.val ∧ reg.val < 13) ∨ (15 ≤ reg.val ∧ reg.val < baseGrp s) ∨ baseProd s + 2 * s ≤ reg.val) →
                  s3 reg = s2 reg := fun reg hreg => by
                dsimp only [s3]
                have ht1 : reg ≠ (topPair2 s K).1 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                have ht2 : reg ≠ (topPair2 s K).2 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                refine h3.2 reg ?_ ht1 ht2
                rcases hreg with h0 | ⟨h9, h13⟩ | ⟨h15, hltg⟩ | hge
                · exact Or.inl h0
                · exact Or.inr ⟨h9, Or.inl (by unfold baseProd; omega), Or.inl (by unfold baseMulAcc; omega)⟩
                · exact Or.inr ⟨by omega, Or.inl (by unfold baseGrp baseProd at *; omega),
                    Or.inl (by unfold baseGrp baseMulAcc at *; omega)⟩
                · exact Or.inr ⟨by unfold baseProd at hge; omega, Or.inr hge,
                    Or.inr (by unfold baseMulAcc baseProd at *; omega)⟩
              have hs3_cur : holdsK e s3 (baseCur s K ck) (hBoundCur s K ck) (c0 ck + evalV ck r.val) :=
                holdsVec_pres sr s3 _ _ _ hsr.2.2.2.2.1 fun reg h1 _ => by
                  rw [hs3_pres2 reg (Or.inr (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))),
                    h2.2.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, Or.inr (by unfold baseCur baseGrp at *; omega)⟩)]
              set s4 := execProg xRel α (mVecAdd (R2_ge9 s K) (baseCur s K ck) (baseProd s) _ _ _ _) s3
              have h4 := mVecAdd_spec xRel α (R2_ge9 s K) (baseCur s K ck) (baseProd s)
                (by unfold baseCur; omega) (by unfold baseProd; omega) (hBoundCur s K ck) (hBoundProd s K)
                (Or.inr (by unfold baseCur baseProd; omega)) _ _ s3 hs3_cur hs3_prod
              have hs4_cur : holdsK e s4 (baseCur s K ck) (hBoundCur s K ck) (c0 ck + evalV ck (r.val + 1)) := by
                unfold holdsK
                rw [heval_step, show c0 ck + (evalV ck r.val + e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val) =
                  (c0 ck + evalV ck r.val) + e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val by ring,
                  ← vecAdd_symm e heAdd]
                exact h4.1
              have hs4_pow : holdsK e s4 (basePow s) (hBoundPow s K) ((e α) ^ r.val) :=
                holdsVec_pres sr s4 _ _ _ hpow_r fun reg h1 h2' => by
                  dsimp only [s4]
                  rw [h4.2 reg (Or.inr ⟨by unfold basePow at h1; omega, Or.inl (by unfold basePow baseCur at *; omega)⟩),
                    hs3_pres2 reg (Or.inr (Or.inr (Or.inl ⟨by unfold basePow at h1; omega, by unfold basePow baseGrp at *; omega⟩))),
                    h2.2.2 reg (Or.inr ⟨by unfold basePow at h1; omega, Or.inl (by unfold basePow baseGrp at *; omega)⟩)]
              have hs4_a : holdsK e s4 baseAlpha (hBoundAlpha s K) (e α) :=
                holdsVec_pres sr s4 _ _ _ hsr.2.1 fun reg h1 h2' => by
                  dsimp only [s4]
                  rw [h4.2 reg (Or.inr ⟨by unfold baseAlpha at h1; omega, Or.inl (by unfold baseAlpha baseCur at *; omega)⟩),
                    hs3_pres2 reg (Or.inr (Or.inr (Or.inl ⟨by unfold baseAlpha at h1; omega, by unfold baseAlpha baseGrp at *; omega⟩))),
                    h2.2.2 reg (Or.inr ⟨by unfold baseAlpha at h1; omega, Or.inl (by unfold baseAlpha baseGrp at *; omega)⟩)]
              have h5 := mVecMul_spec xRel α hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
                (by unfold basePow; omega) (by unfold basePow; omega) (by unfold baseAlpha; omega) (by unfold baseMulAcc; omega)
                (hBoundPow s K) (hBoundPow s K) (hBoundAlpha s K) (hBoundMulAcc s K)
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (Or.inr (by unfold basePow baseMulAcc; omega))
                (Or.inr (by unfold baseAlpha baseMulAcc; omega))
                (topPair2 s K) (by dsimp only [topPair2, mkPair]; omega) (by dsimp only [topPair2, mkPair]; omega)
                (by intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair] at this; omega)
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseMulAcc]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, basePow]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseAlpha]; omega))
                (Or.inl (by dsimp only [topPair2, mkPair, baseAlpha]; omega))
                _ _ s4 hs4_pow hs4_a
              have hs5_pres : ∀ reg : Fin (R2 s K),
                  (reg.val = 0 ∨ (9 ≤ reg.val ∧ reg.val < 13) ∨ (15 ≤ reg.val ∧ reg.val < basePow s) ∨ baseProd s + 2 * s ≤ reg.val) →
                  execProg xRel α (mVecMul hs c (R2_ge9 s K) (basePow s) (basePow s) baseAlpha (baseMulAcc s)
                    _ _ _ _ _ _ _ _ _ (topPair2 s K) _ _ _ _ _) s4 reg = s4 reg := fun reg hreg => by
                have ht1 : reg ≠ (topPair2 s K).1 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                have ht2 : reg ≠ (topPair2 s K).2 := by
                  intro heq; have := congrArg Fin.val heq; dsimp only [topPair2, mkPair, baseProd] at this hreg; omega
                refine h5.2 reg ?_ ht1 ht2
                rcases hreg with h0 | ⟨h9, h13⟩ | ⟨h15, hltp⟩ | hge
                · exact Or.inl h0
                · exact Or.inr ⟨h9, Or.inl (by unfold basePow; omega), Or.inl (by unfold baseMulAcc; omega)⟩
                · exact Or.inr ⟨by omega, Or.inl hltp, Or.inl (by unfold basePow baseMulAcc at *; omega)⟩
                · exact Or.inr ⟨by unfold baseProd at hge; omega, Or.inr (by unfold basePow baseProd at *; omega),
                    Or.inr (by unfold baseMulAcc baseProd at *; omega)⟩
              refine ⟨?_, ?_, ?_, fun _ => ?_, ?_, fun ck' hne => ?_⟩
              · rw [hs5_pres (ok2 s K) (Or.inl rfl)]
                dsimp only [s4]
                rw [h4.2 (ok2 s K) (Or.inl rfl),
                  hs3_pres2 (ok2 s K) (Or.inl rfl), h2.2.2 (ok2 s K) (Or.inl rfl), hsr.1]
              · exact holdsVec_pres s4 _ _ _ _ hs4_a fun reg h1 h2' =>
                  hs5_pres reg (Or.inr (Or.inr (Or.inl ⟨by unfold baseAlpha at h1; omega, by unfold baseAlpha basePow at *; omega⟩)))
              · refine ⟨?_, ?_⟩
                · rw [hs5_pres _ (Or.inr (Or.inl (by dsimp only [prevV2, mkPair]; omega)))]
                  dsimp only [s4]
                  rw [h4.2 _ (Or.inr ⟨by dsimp only [prevV2, mkPair]; omega, Or.inl (by dsimp only [prevV2, mkPair, baseCur]; omega)⟩),
                    hs3_pres2 _ (Or.inr (Or.inl (by dsimp only [prevV2, mkPair]; omega)))]; exact h2.2.1.1
                · rw [hs5_pres _ (Or.inr (Or.inl (by dsimp only [prevV2, mkPair]; omega)))]
                  dsimp only [s4]
                  rw [h4.2 _ (Or.inr ⟨by dsimp only [prevV2, mkPair]; omega, Or.inl (by dsimp only [prevV2, mkPair, baseCur]; omega)⟩),
                    hs3_pres2 _ (Or.inr (Or.inl (by dsimp only [prevV2, mkPair]; omega)))]; exact h2.2.1.2
              · unfold holdsK; rw [pow_succ, ← vecMul_symm hs c e heMul]; exact h5.1
              · exact holdsVec_pres s4 _ _ _ _ hs4_cur fun reg h1 _ =>
                  hs5_pres reg (Or.inr (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega))))
              · exact holdsVec_pres sr _ _ _ _ (hsr.2.2.2.2.2 ck' hne) fun reg h1 h2' => by
                  have hd := hDisjCur_ne s K ck' ck hne
                  rw [hs5_pres reg (Or.inr (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega))))]
                  dsimp only [s4]
                  rw [h4.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, by omega⟩),
                    hs3_pres2 reg (Or.inr (Or.inr (Or.inr (by unfold baseCur baseProd at *; omega)))),
                    h2.2.2 reg (Or.inr ⟨by unfold baseCur at h1; omega, Or.inr (by unfold baseCur baseGrp at *; omega)⟩)]
            · simp only [hlt, ↓reduceIte, execProg_nil]
              have hzero_vec : c2VDiffVec h n s L K xRel i ck r = vecZero := by
                funext u; unfold c2VDiffVec vecZero
                have : ¬ (ck.val * (s * L) + r.val * s + u.val < n) := by omega
                simp [this]
              have heval_eq : evalV ck (r.val + 1) = evalV ck r.val := by
                rw [heval_step, hzero_vec, he0, zero_mul, add_zero]
              have hmin : min (ck.val * (s * L) + (r.val + 1) * s) n = min (ck.val * (s * L) + r.val * s) n := by
                have : (r.val + 1) * s = r.val * s + s := by ring
                omega
              refine ⟨hsr.1, hsr.2.1, by simpa [hmin] using hsr.2.2.1,
                fun hlt' => by have : (r.val + 1) * s = r.val * s + s := (by ring); omega, ?_, hsr.2.2.2.2.2⟩
              rw [heval_eq]; exact hsr.2.2.2.2.1)
        have heq_ck : ck.val * (s * L) + L * s = (ck.val + 1) * (s * L) := by ring
        refine ⟨hrunR.1, hrunR.2.1, by simpa [heq_ck] using hrunR.2.2.1, fun ck' => ?_⟩
        by_cases hEq : ck' = ck
        · subst hEq; simpa using hrunR.2.2.2.2.1
        · have hcond : (ck'.val < ck.val + 1) ↔ (ck'.val < ck.val) := by
            have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega
          simpa [hcond] using hrunR.2.2.2.2.2 ck' hEq)
  have heval_all : ∀ ck : Fin K, evalV ck L = ∑ r : Fin L, e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val := fun ck => by
    dsimp only [evalV]
    have hfilt : Finset.univ.filter (fun r : Fin L => r.val < L) = Finset.univ := by ext r; simp
    rw [hfilt]
  exact ⟨hrunCk.1, hrunCk.2.1, fun ck => by simpa [ck.isLt, heval_all ck] using hrunCk.2.2.2 ck⟩

def c2DefectVec (h n s L K : ℕ) (xRel : EGrid h n → ZMod 3)
    (i : Fin h) (ck : Fin K) (r : Fin L) : Vec s := fun u =>
  if hj : ck.val * (s * L) + r.val * s + u.val < n then
    let j : Fin n := ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩
    xRel (Sum.inl (i.castSucc, j)) + xRel (Sum.inr (i, j.succ)) -
      xRel (Sum.inr (i, j.castSucc)) - xRel (Sum.inl (i.succ, j))
  else 0

lemma c2DefectVec_eq (h n s L K : ℕ) (xRel : EGrid h n → ZMod 3)
    (i : Fin h) (ck : Fin K) (r : Fin L) :
    c2DefectVec h n s L K xRel i ck r =
      vecSub (vecAdd (c2HVec h n s L K xRel i.castSucc ck r) (c2VDiffVec h n s L K xRel i ck r))
        (c2HVec h n s L K xRel i.succ ck r) := by
  funext u
  unfold c2DefectVec vecSub vecAdd c2HVec c2VDiffVec
  split_ifs with hj
  · dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]; ring
  · simp

lemma progCase2_spec {KF : Type} [Field KF] (h n s L K : ℕ) (hs : 0 < s)
    (hcover : n ≤ K * (s * L))
    (e : Vec s ≃ KF) (c : Vec s)
    (he0 : e vecZero = 0) (he1 : e vecOne = 1)
    (heAdd : ∀ a b, e (vecAdd a b) = e a + e b)
    (heSub : ∀ a b, e (vecSub a b) = e a - e b)
    (heMul : ∀ a b, e (vecMul hs c a b) = e a * e b)
    (xRel : EGrid h n → ZMod 3) (α : Vec s) :
    execProg xRel α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) = true ↔
      ∀ (i : Fin h) (ck : Fin K),
        ∑ r : Fin L, e (c2DefectVec h n s L K xRel i ck r) * (e α) ^ r.val = 0 := by
  let polyH (i : Fin (h + 1)) (ck : Fin K) : KF :=
    ∑ r : Fin L, e (c2HVec h n s L K xRel i ck r) * (e α) ^ r.val
  let polyV (i : Fin h) (ck : Fin K) : KF :=
    ∑ r : Fin L, e (c2VDiffVec h n s L K xRel i ck r) * (e α) ^ r.val
  let polyD (i : Fin h) (ck : Fin K) : KF :=
    ∑ r : Fin L, e (c2DefectVec h n s L K xRel i ck r) * (e α) ^ r.val
  have hpolyD : ∀ (i : Fin h) (ck : Fin K), polyD i ck = polyH i.castSucc ck + polyV i ck - polyH i.succ ck := fun i ck => by
    dsimp only [polyD, polyH, polyV]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [c2DefectVec_eq, heSub, heAdd]; ring
  unfold progCase2 c2Body
  simp only [execProg_append]
  set stS := execProg xRel α (c2Startup h n s K) (fun _ => false)
  have hS : stS (ok2 s K) = true ∧ holdsK e stS baseAlpha (hBoundAlpha s K) (e α) := by
    unfold stS c2Startup
    rw [execProg_append]
    set s0 := execProg xRel α [.rConst (ok2 s K) true] (fun _ => false)
    have hs0 : s0 (ok2 s K) = true := by simp [s0, execProg, execInstr]
    have hmap : ((List.finRange s).map fun u =>
        RegInstr.rFreeTrit (E := EGrid h n) u (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).1
          (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).2 (vecPair_ne _ _ _ _ _)) =
        (List.finRange s).flatMap fun u =>
          [.rFreeTrit u (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).1
            (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).2 (vecPair_ne _ _ _ _ _)] := by
      induction (List.finRange s) with
      | nil => rfl
      | cons a rest ih => simp [ih]
    rw [hmap]
    let Pf : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
      st (ok2 s K) = true ∧ ∀ u : Fin s, u.val < m → holdsTrit st (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u) (α u)
    have hrunF : Pf s (execProg xRel α ((List.finRange s).flatMap fun u =>
        [.rFreeTrit u (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).1
          (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).2 (vecPair_ne _ _ _ _ _)]) s0) := by
      refine execProg_finRange_flatMap xRel α s _ Pf s0 ⟨hs0, fun _ hu => by omega⟩
        (fun u st hst => by
          refine ⟨?_, fun u' hu' => ?_⟩
          · have h1 : ok2 s K ≠ (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).1 := by
              intro heq; have := congrArg Fin.val heq; dsimp only [ok2, vecPair, mkPair, baseAlpha] at this; omega
            have h2 : ok2 s K ≠ (vecPair (R2 s K) baseAlpha s (hBoundAlpha s K) u).2 := by
              intro heq; have := congrArg Fin.val heq; dsimp only [ok2, vecPair, mkPair, baseAlpha] at this; omega
            simp [execProg, execInstr, h1, h2, hst.1]
          · by_cases hEq : u' = u
            · subst hEq
              have hne := vecPair_ne (R2 s K) baseAlpha s (hBoundAlpha s K) u'
              exact ⟨by simp [execProg, execInstr], by simp [execProg, execInstr, hne.symm]⟩
            · have hd := vecPair_disj_coord (R2 s K) baseAlpha s (hBoundAlpha s K) u' u hEq
              have hp := hst.2 u' (by have : u'.val ≠ u.val := fun h => hEq (Fin.ext h); omega)
              exact ⟨by simp [execProg, execInstr, hd.1, hd.2.1, hp.1],
                     by simp [execProg, execInstr, hd.2.2.1, hd.2.2.2, hp.2]⟩)
    exact ⟨hrunF.1, holdsK_of_vec e _ _ _ α (fun u => hrunF.2 u u.isLt)⟩
  set stZ := execProg xRel α (c2ZeroAccs h n s K) stS
  have hZ : stZ (ok2 s K) = true ∧ holdsK e stZ baseAlpha (hBoundAlpha s K) (e α) ∧
      (∀ ck : Fin K, holdsK e stZ (basePrev s ck) (hBoundPrev s K ck) 0) ∧
      (∀ ck : Fin K, holdsK e stZ (baseCur s K ck) (hBoundCur s K ck) 0) := by
    unfold stZ c2ZeroAccs
    rw [execProg_append]
    let Pz1 : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
      st (ok2 s K) = true ∧ holdsK e st baseAlpha (hBoundAlpha s K) (e α) ∧
      ∀ ck : Fin K, ck.val < m → holdsK e st (basePrev s ck) (hBoundPrev s K ck) 0
    set stZ1 := execProg xRel α ((List.finRange K).flatMap fun ck => mVecSet (basePrev s ck) (hBoundPrev s K ck) vecZero) stS
    have hz1 : Pz1 K stZ1 := by
      unfold stZ1
      refine execProg_finRange_flatMap xRel α K _ Pz1 stS ⟨hS.1, hS.2, fun _ hm => by omega⟩
        (fun ck st hst => by
          have hm := mVecSet_spec xRel α (basePrev s ck) (hBoundPrev s K ck) vecZero st
          refine ⟨by rw [hm.2 _ (Or.inl (by dsimp only [ok2, basePrev]; omega))]; exact hst.1,
            holdsVec_pres st _ _ _ _ hst.2.1 fun reg _ h2' => hm.2 reg (Or.inl (by unfold baseAlpha basePrev at *; omega)),
            fun ck' hck' => ?_⟩
          by_cases hEq : ck' = ck
          · subst hEq; rw [← he0]; exact holdsK_of_vec e _ _ _ vecZero hm.1
          · have hd := hDisjPrev_ne s K ck' ck hEq
            have hp := hst.2.2 ck' (by have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega)
            exact holdsVec_pres st _ _ _ _ hp fun reg h1 h2' => hm.2 reg (by omega))
    let Pz2 : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
      st (ok2 s K) = true ∧ holdsK e st baseAlpha (hBoundAlpha s K) (e α) ∧
      (∀ ck : Fin K, holdsK e st (basePrev s ck) (hBoundPrev s K ck) 0) ∧
      ∀ ck : Fin K, ck.val < m → holdsK e st (baseCur s K ck) (hBoundCur s K ck) 0
    have hz2 : Pz2 K (execProg xRel α ((List.finRange K).flatMap fun ck => mVecSet (baseCur s K ck) (hBoundCur s K ck) vecZero) stZ1) := by
      refine execProg_finRange_flatMap xRel α K _ Pz2 stZ1
        ⟨hz1.1, hz1.2.1, fun ck => hz1.2.2 ck ck.isLt, fun _ hm => by omega⟩
        (fun ck st hst => by
          have hm := mVecSet_spec xRel α (baseCur s K ck) (hBoundCur s K ck) vecZero st
          refine ⟨by rw [hm.2 _ (Or.inl (by dsimp only [ok2, baseCur]; omega))]; exact hst.1,
            holdsVec_pres st _ _ _ _ hst.2.1 fun reg _ h2' => hm.2 reg (Or.inl (by unfold baseAlpha baseCur at *; omega)),
            fun ck' => holdsVec_pres st _ _ _ _ (hst.2.2.1 ck') fun reg _ h2' =>
              hm.2 reg (Or.inl (by have := hDisjPrevCur s K ck' ck; omega)),
            fun ck' hck' => ?_⟩
          by_cases hEq : ck' = ck
          · subst hEq; rw [← he0]; exact holdsK_of_vec e _ _ _ vecZero hm.1
          · have hd := hDisjCur_ne s K ck' ck hEq
            have hp := hst.2.2.2 ck' (by have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega)
            exact holdsVec_pres st _ _ _ _ hp fun reg h1 h2' => hm.2 reg (by omega))
    exact ⟨hz2.1, hz2.2.1, hz2.2.2.1, fun ck => hz2.2.2.2 ck ck.isLt⟩
  set st0 := execProg xRel α (c2ScanHRow h n s L K hs c ⟨0, by omega⟩ false true) stZ
  have hRow0 := c2ScanHRow_spec h n s L K hs e c he0 he1 heAdd heSub heMul xRel α
    ⟨0, by omega⟩ false true (fun _ => 0) (fun _ => 0) stZ hZ.2.1 hZ.2.2.1 hZ.2.2.2
  have hst0_ok : st0 (ok2 s K) = true := hRow0.1.trans hZ.1
  have hst0_cur : ∀ ck : Fin K, holdsK e st0 (baseCur s K ck) (hBoundCur s K ck) (polyH ⟨0, by omega⟩ ck) := fun ck => by
    have h0 := hRow0.2.2.2 ck
    simp only [↓reduceIte, zero_add] at h0
    exact h0
  let Pstrip : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m st =>
    (st (ok2 s K) = true ↔ ∀ (i : Fin h), i.val < m → ∀ ck : Fin K, polyD i ck = 0) ∧
    holdsK e st baseAlpha (hBoundAlpha s K) (e α) ∧
    (∀ hm : m ≤ h, ∀ ck : Fin K, holdsK e st (baseCur s K ck) (hBoundCur s K ck) (polyH ⟨m, by omega⟩ ck))
  have hstrips := execProg_finRange_flatMap xRel α h (c2Strip h n s L K hs c) Pstrip st0
    ⟨by simp [hst0_ok], hRow0.2.1, fun _ ck => hst0_cur ck⟩
    (fun i st hst => by
      have hi_le : i.val ≤ h := Nat.le_of_lt i.isLt
      have hcur_in : ∀ ck : Fin K, holdsK e st (baseCur s K ck) (hBoundCur s K ck) (polyH i.castSucc ck) :=
        hst.2.2 hi_le
      unfold c2Strip
      simp only [execProg_append]
      set stV := execProg xRel α (c2ScanVRow h n s L K hs c i) st
      have hV := c2ScanVRow_spec h n s L K hs hcover e c he0 he1 heAdd heMul xRel α i
        (fun ck => polyH i.castSucc ck) st hst.2.1 hcur_in
      set stSh := execProg xRel α (c2ShiftAcc h n s K) stV
      have hSh : stSh (ok2 s K) = stV (ok2 s K) ∧
          holdsK e stSh baseAlpha (hBoundAlpha s K) (e α) ∧
          (∀ ck : Fin K, holdsK e stSh (basePrev s ck) (hBoundPrev s K ck) (polyH i.castSucc ck + polyV i ck)) ∧
          (∀ ck : Fin K, holdsK e stSh (baseCur s K ck) (hBoundCur s K ck) 0) := by
        let Psh : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m sS =>
          sS (ok2 s K) = stV (ok2 s K) ∧
          holdsK e sS baseAlpha (hBoundAlpha s K) (e α) ∧
          (∀ ck : Fin K, ck.val < m → holdsK e sS (basePrev s ck) (hBoundPrev s K ck) (polyH i.castSucc ck + polyV i ck)) ∧
          (∀ ck : Fin K, holdsK e sS (baseCur s K ck) (hBoundCur s K ck)
            (if ck.val < m then 0 else polyH i.castSucc ck + polyV i ck))
        have hrunSh : Psh K stSh := by
          unfold stSh c2ShiftAcc
          refine execProg_finRange_flatMap xRel α K _ Psh stV
            ⟨rfl, hV.2.1, fun _ hm => by omega, fun ck => by simpa [polyV] using hV.2.2 ck⟩
            (fun ck sS hsS => by
            rw [execProg_append]
            have hcur_ck : holdsK e sS (baseCur s K ck) (hBoundCur s K ck) (polyH i.castSucc ck + polyV i ck) := by
              simpa using hsS.2.2.2 ck
            set sS1 := execProg xRel α (mVecCopy (baseCur s K ck) (basePrev s ck) (hBoundCur s K ck) (hBoundPrev s K ck)
              (Or.inr (hDisjPrevCur s K ck ck))) sS
            have hc1 := mVecCopy_spec xRel α (baseCur s K ck) (basePrev s ck) (hBoundCur s K ck) (hBoundPrev s K ck)
              (Or.inr (hDisjPrevCur s K ck ck)) _ sS hcur_ck
            have hc2 := mVecSet_spec xRel α (baseCur s K ck) (hBoundCur s K ck) vecZero sS1
            refine ⟨?_,
              holdsVec_pres sS _ _ _ _ hsS.2.1 fun reg _ h2' => by
                rw [hc2.2 reg (Or.inl (by unfold baseAlpha baseCur at *; omega))]
                dsimp only [sS1]
                rw [hc1.2 reg (Or.inl (by unfold baseAlpha basePrev at *; omega))],
              fun ck' hck' => ?_, fun ck' => ?_⟩
            · rw [hc2.2 _ (Or.inl (by dsimp only [ok2, baseCur]; omega))]
              dsimp only [sS1]
              rw [hc1.2 _ (Or.inl (by dsimp only [ok2, basePrev]; omega)), hsS.1]
            · by_cases hEq : ck' = ck
              · subst hEq
                exact holdsVec_pres sS1 _ _ _ _ hc1.1 fun reg _ h2' =>
                  hc2.2 reg (Or.inl (by have := hDisjPrevCur s K ck' ck'; omega))
              · have hd := hDisjPrev_ne s K ck' ck hEq
                have hp := hsS.2.2.1 ck' (by have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega)
                exact holdsVec_pres sS _ _ _ _ hp fun reg h1 h2' => by
                  rw [hc2.2 reg (Or.inl (by have := hDisjPrevCur s K ck' ck; omega))]
                  dsimp only [sS1]
                  rw [hc1.2 reg (by omega)]
            · by_cases hEq : ck' = ck
              · subst hEq; simp only [Nat.lt_succ_self, ↓reduceIte]
                rw [← he0]; exact holdsK_of_vec e _ _ _ vecZero hc2.1
              · have hd := hDisjCur_ne s K ck' ck hEq
                have hcond : (ck'.val < ck.val + 1) ↔ (ck'.val < ck.val) := by
                  have : ck'.val ≠ ck.val := fun h => hEq (Fin.ext h); omega
                simp only [hcond]
                exact holdsVec_pres sS _ _ _ _ (hsS.2.2.2 ck') fun reg h1 h2' => by
                  rw [hc2.2 reg (by omega)]
                  dsimp only [sS1]
                  rw [hc1.2 reg (Or.inr (by have := hDisjPrevCur s K ck ck'; omega))])
        exact ⟨hrunSh.1, hrunSh.2.1, fun ck => hrunSh.2.2.1 ck ck.isLt,
          fun ck => by simpa [ck.isLt] using hrunSh.2.2.2 ck⟩
      set stH := execProg xRel α (c2ScanHRow h n s L K hs c i.succ true true) stSh
      have hH := c2ScanHRow_spec h n s L K hs e c he0 he1 heAdd heSub heMul xRel α
        i.succ true true (fun ck => polyH i.castSucc ck + polyV i ck) (fun _ => 0) stSh
        hSh.2.1 hSh.2.2.1 hSh.2.2.2
      have hstH_prev : ∀ ck : Fin K, holdsK e stH (basePrev s ck) (hBoundPrev s K ck) (polyD i ck) := fun ck => by
        rw [hpolyD i ck]; simpa [polyH] using hH.2.2.1 ck
      have hstH_cur : ∀ ck : Fin K, holdsK e stH (baseCur s K ck) (hBoundCur s K ck) (polyH i.succ ck) := fun ck => by
        simpa [polyH] using hH.2.2.2 ck
      let Pch : ℕ → (Fin (R2 s K) → Bool) → Prop := fun m sC =>
        (sC (ok2 s K) = true ↔ stH (ok2 s K) = true ∧ ∀ ck : Fin K, ck.val < m → polyD i ck = 0) ∧
        ∀ reg : Fin (R2 s K), 6 ≤ reg.val → sC reg = stH reg
      have hCh : Pch K (execProg xRel α (c2CheckPrev h n s K) stH) := by
        unfold c2CheckPrev
        refine execProg_finRange_flatMap xRel α K _ Pch stH ⟨by simp, fun _ _ => rfl⟩
          (fun ck sC hsC => by
          have hp_ck : holdsK e sC (basePrev s ck) (hBoundPrev s K ck) (polyD i ck) :=
            holdsVec_pres stH sC _ _ _ (hstH_prev ck) fun reg h1 _ => hsC.2 reg (by unfold basePrev at h1; omega)
          have hcz := mVecCheckZero_spec xRel α (R2_ge9 s K) (basePrev s ck)
            (by unfold basePrev; omega) (hBoundPrev s K ck) (e.symm (polyD i ck)) sC hp_ck
          refine ⟨?_, fun reg hreg => by rw [hcz.2 reg hreg, hsC.2 reg hreg]⟩
          change execProg xRel α (mVecCheckZero _ _ _ _) sC ⟨0, _⟩ = true ↔ _
          rw [hcz.1]
          have hsym0 : e.symm (polyD i ck) = vecZero ↔ polyD i ck = 0 := by
            rw [← he0, Equiv.symm_apply_eq]
          rw [hsym0]
          have hsC_ok : sC ⟨0, by unfold R2; omega⟩ = sC (ok2 s K) := rfl
          rw [hsC_ok, hsC.1]
          constructor
          · rintro ⟨⟨h1, hall⟩, hck0⟩
            refine ⟨h1, fun ck' hck' => ?_⟩
            by_cases hEq : ck'.val = ck.val
            · have : ck' = ck := Fin.ext hEq; subst this; exact hck0
            · exact hall ck' (by omega)
          · rintro ⟨h1, hall⟩
            exact ⟨⟨h1, fun ck' hck' => hall ck' (by omega)⟩, hall ck (by omega)⟩)
      refine ⟨?_,
        holdsVec_pres stH _ _ _ _ hH.2.1 fun reg h1 _ => hCh.2 reg (by unfold baseAlpha at h1; omega),
        fun _ ck => holdsVec_pres stH _ _ _ _ (hstH_cur ck) fun reg h1 _ => hCh.2 reg (by unfold baseCur at h1; omega)⟩
      change execProg xRel α (c2CheckPrev h n s K) stH (ok2 s K) = true ↔ _
      rw [hCh.1]; dsimp only [stH]; rw [hH.1, hSh.1]; dsimp only [stV]; rw [hV.1, hst.1]
      constructor
      · rintro ⟨hprev, hcur⟩ i' hi' ck
        by_cases hEq : i'.val = i.val
        · have : i' = i := Fin.ext hEq; subst this; exact hcur ck ck.isLt
        · exact hprev i' (by omega) ck
      · intro hall
        exact ⟨fun i' hi' ck => hall i' (by omega) ck, fun ck _ => hall i (by omega) ck⟩)
  rw [hstrips.1]
  exact ⟨fun h' i ck => h' i i.isLt ck, fun h' i _ ck => h' i ck⟩

lemma case2_solve (h n B : ℕ) (hn : 9 ≤ n) (_hnh : n ≤ h) (hB : 54 ≤ B) :
    ∃ (a m D : ℕ) (G : SimpleGraph (EGrid h n ⊕ Fin a))
      (bag : Fin m → Finset (EGrid h n ⊕ Fin a)) (mark : EGrid h n → Fin m),
      0 < D ∧ D ≤ B ∧ D ≤ 6 * n ∧
      (∀ (d : DecidableRel G.Adj) v, (@Finset.filter _ (fun u => G.Adj v u) (fun u => d v u) Finset.univ).card ≤ 100000) ∧
      (∀ (f : Fintype G.edgeSet),
        (h + 1) * n + h * (n + 1) + a + (@SimpleGraph.edgeFinset _ G f).card + m ≤
          100000 * (h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1))) ∧
      (∀ j, (bag j).card ≤ 100000 * (1 + Nat.log 3 (n + 1) + n / B)) ∧
      (∀ v, ∃ j, v ∈ bag j) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
      Function.Injective mark ∧ (∀ i j, keyGrid h n i < keyGrid h n j → mark i < mark j) ∧
      (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
      ∀ (x : EGrid h n → ZMod 3)
        (dp : DecidablePred (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)),
        let F := (@Finset.filter _ (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u) dp Finset.univ).card
        (flatGrid h n x → F = 2 * D) ∧ (¬ flatGrid h n x → D ≤ F ∧ 4 * F ≤ 5 * D) := by
  classical
  let M := min n (B / 6)
  have hM9 : 9 ≤ M := by dsimp only [M]; omega
  let s := Nat.log 3 M
  have hs2 : 2 ≤ s := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 2 ≤ M)
  have hs : 0 < s := by omega
  have hs_log : s ≤ Nat.log 3 (n + 1) := Nat.log_mono_right (by dsimp only [M]; omega)
  let μ := 3 ^ s
  have hμ9 : 9 ≤ μ := Nat.pow_le_pow_right (by decide : 0 < 3) hs2
  have hμ_le_M : μ ≤ M := Nat.pow_log_le_self 3 (by omega)
  have hM_lt : M < 3 * μ := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 3) M
    dsimp only [μ, s] at h1 ⊢
    rw [pow_succ'] at h1
    exact h1
  have hs_le_n : s ≤ n := le_trans (nat_le_three_pow s) (le_trans hμ_le_M (min_le_left _ _))
  let L := μ / 4
  have hL2 : 2 ≤ L := by dsimp only [L]; omega
  have hL_pos : 0 < L := by omega
  have h4L : 4 * L ≤ μ := by dsimp only [L]; omega
  have hμ_lt_6L : μ < 6 * L := by dsimp only [L]; omega
  have hM_lt_18L : M < 18 * L := by omega
  let Bch := s * L
  have hBch4 : 4 ≤ Bch := by
    have : 2 * 2 ≤ s * L := Nat.mul_le_mul hs2 hL2
    dsimp only [Bch]; omega
  let K := (n + Bch - 1) / Bch
  have hcover : n ≤ K * Bch := by
    have hlt := Nat.lt_div_mul_add (a := n + Bch - 1) (b := Bch) (by omega)
    dsimp only [K]; omega
  have hK_le_div : K ≤ n / Bch + 1 := by
    have hlt := Nat.lt_div_mul_add (a := n) (b := Bch) (by omega)
    have hmul : Bch * (n / Bch + 2) = (n / Bch) * Bch + Bch + Bch := by ring
    have hlt2 : n + Bch - 1 < Bch * (n / Bch + 2) := by omega
    have hdiv_lt : (n + Bch - 1) / Bch < n / Bch + 2 := Nat.div_lt_of_lt_mul hlt2
    dsimp only [K]; omega
  have hKn : K ≤ n := by
    have h1 : (n / Bch) * Bch ≤ n := Nat.div_mul_le_self n Bch
    have h2 : 4 * (n / Bch) ≤ (n / Bch) * Bch := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hBch4
    omega
  have hKs_bound : K * s ≤ 108 * (1 + Nat.log 3 (n + 1) + n / B) := by
    have hdiv_s : (n / Bch) * s ≤ n / L := by
      rw [Nat.le_div_iff_mul_le hL_pos]
      have : (n / Bch) * s * L = (n / Bch) * Bch := by dsimp only [Bch]; ring
      rw [this]; exact Nat.div_mul_le_self n Bch
    have hdiv_L : n / L ≤ 108 * (n / B + 1) := by
      rcases le_total n (B / 6) with hle | hge
      · have hMn : M = n := min_eq_left hle
        have hn_lt : n < 18 * L := by rw [← hMn]; exact hM_lt_18L
        have hlt18 : n / L < 18 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hn_lt)
        have h108 : 108 * 1 ≤ 108 * (n / B + 1) := Nat.mul_le_mul_left 108 (Nat.succ_pos _)
        omega
      · have hMB : M = B / 6 := min_eq_right hge
        have hB6_lt : B / 6 < 18 * L := by rw [← hMB]; exact hM_lt_18L
        have hB_lt : B < 108 * L := by omega
        have hlt_n := Nat.lt_div_mul_add (a := n) (b := B) (by omega)
        have h1 : n < (n / B + 1) * B := by
          have : (n / B + 1) * B = (n / B) * B + B := by ring
          omega
        have h2 : (n / B + 1) * B ≤ (n / B + 1) * (108 * L) := Nat.mul_le_mul_left _ (le_of_lt hB_lt)
        have h3 : n < L * (108 * (n / B + 1)) := by
          have : L * (108 * (n / B + 1)) = (n / B + 1) * (108 * L) := by ring
          omega
        have : n / L < 108 * (n / B + 1) := Nat.div_lt_of_lt_mul h3
        omega
    have h1 : K * s ≤ (n / Bch + 1) * s := Nat.mul_le_mul_right s hK_le_div
    rw [Nat.add_mul, one_mul] at h1
    omega
  obtain ⟨KF, instField, instFintype, e, c, hcardK, he0, he1, heAdd, heSub, heMul⟩ :=
    exists_gf3_field s hs
  let : Field KF := instField
  let : Fintype KF := instFintype
  obtain ⟨a, m, G, bag, mark, ha, hm, hdeg, hedge, hbag, hcov, hadj, hrun, hinj, hmono, hinl, hcnt⟩ :=
    transport_compiled (keyGrid h n) (h * (2 * n + 1) + n) (keyGrid_lt h n)
      (progCase2 h n s L K hs c) (ok2 s K)
      (progCase2_reads h n s L K hs c hcover)
      (c2FreeStep h n s L K hs c)
      (progCase2_freeStep_spec h n s L K hs c).1
      (progCase2_freeStep_spec h n s L K hs c).2
  refine ⟨a, m, 6 * μ, G, bag, mark, by omega, ?_, ?_,
    fun d v => le_trans (hdeg d v) (by omega), ?_, ?_, hcov, hadj, hrun, hinj, hmono, hinl, ?_⟩
  · have : μ ≤ B / 6 := le_trans hμ_le_M (min_le_right _ _); omega
  · have : μ ≤ n := le_trans hμ_le_M (min_le_left _ _); omega
  · intro f
    have he := hedge f
    have hlen := progCase2_len h n s L K hs c hKn hs_le_n
    have hR2 : R2 s K = 15 + 10 * s + 4 * K * s := rfl
    have hhn1 : (h + 1) * n ≤ (h + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have hhn2 : h * (n + 1) ≤ (h + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (h + 1) * (n + 1) * 1 ≤ (h + 1) * (n + 1) * s := Nat.mul_le_mul_left _ hs
    have h2 : K * s ≤ (h + 1) * (n + 1) * s := by
      have : K ≤ (h + 1) * (n + 1) := le_trans hKn (le_trans (by omega : n ≤ n + 1) (Nat.le_mul_of_pos_left _ (by omega)))
      exact Nat.mul_le_mul_right s this
    have h3 : s ≤ (h + 1) * (n + 1) * s := Nat.le_mul_of_pos_left s (by positivity)
    have h4 : (h + 1) * n + h * (n + 1) + a + (@SimpleGraph.edgeFinset _ G f).card + m ≤
        100000 * ((h + 1) * (n + 1) * s) := by
      have hlen' : (progCase2 h n s L K hs c).length ≤ 1600 * ((h + 1) * (n + 1) * s) := by
        simpa [mul_assoc] using hlen
      have hR2_eq : 4 * K * s = 4 * (K * s) := by ring
      have hR2' : R2 s K ≤ 30 * ((h + 1) * (n + 1) * s) := by omega
      omega
    have h5 : (h + 1) * (n + 1) * s ≤ (h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ 100000 * ((h + 1) * (n + 1) * s) := h4
      _ ≤ 100000 * ((h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1))) := Nat.mul_le_mul_left _ h5
      _ = 100000 * (h + 1) * (n + 1) * (1 + Nat.log 3 (n + 1)) := by ring
  · intro j
    have hbag_calc : 32 + 10 * s + 4 * (K * s) ≤ 100000 * (1 + Nat.log 3 (n + 1) + n / B) := by
      have h1 : 32 + 10 * s + 4 * (K * s) ≤ 32 + 10 * Nat.log 3 (n + 1) + 4 * (108 * (1 + Nat.log 3 (n + 1) + n / B)) := by
        omega
      generalize Nat.log 3 (n + 1) = g at h1 ⊢
      generalize n / B = d at h1 ⊢
      omega
    calc (bag j).card ≤ R2 s K + 17 := hbag j
      _ = 32 + 10 * s + 4 * (K * s) := by unfold R2; ring
      _ ≤ 100000 * (1 + Nat.log 3 (n + 1) + n / B) := hbag_calc
  · intro x dp
    dsimp only
    rw [hcnt x dp]
    have hcardV : Fintype.card (Fin s → ZMod 3) = μ := by
      simp [ZMod.card, μ]
    constructor
    · intro hf
      have hsum : ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
          (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) =
          ∑ _σ : Equiv.Perm (ZMod 3), ∑ _α : Fin s → ZMod 3, 2 := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => ?_
        have hfl : flatGrid h n (fun e0 => σ.symm (x e0)) := (flatGrid_perm_iff h n σ x).mpr hf
        have hok : execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) = true := by
          rw [progCase2_spec h n s L K hs hcover e c he0 he1 heAdd heSub heMul]
          intro i ck
          apply Finset.sum_eq_zero
          intro r _
          have hdz : c2DefectVec h n s L K (fun e0 => σ.symm (x e0)) i ck r = vecZero := by
            funext u; unfold c2DefectVec vecZero
            split_ifs with hj
            · have heq := hfl i ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩
              calc σ.symm (x (Sum.inl (i.castSucc, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) +
                    σ.symm (x (Sum.inr (i, Fin.succ ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) -
                    σ.symm (x (Sum.inr (i, Fin.castSucc ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) -
                    σ.symm (x (Sum.inl (i.succ, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩)))
                  = (σ.symm (x (Sum.inl (i.succ, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) +
                    σ.symm (x (Sum.inr (i, Fin.castSucc ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩)))) -
                    σ.symm (x (Sum.inr (i, Fin.castSucc ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) -
                    σ.symm (x (Sum.inl (i.succ, ⟨ck.val * (s * L) + r.val * s + u.val, hj⟩))) := by rw [heq]
                _ = 0 := by ring
            · rfl
          rw [hdz, he0, zero_mul]
        simp [hok]
      rw [hsum]
      simp [Finset.sum_const, card_perm_zmod3, hcardV]; ring
    · intro hnf
      have hge : 6 * μ ≤ ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
          (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) := by
        have h1 : ∑ _σ : Equiv.Perm (ZMod 3), ∑ _α : Fin s → ZMod 3, 1 ≤
            ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
              (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        simpa [Finset.sum_const, card_perm_zmod3, hcardV] using h1
      have hle : ∑ σ : Equiv.Perm (ZMod 3), ∑ α : Fin s → ZMod 3,
          (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) ≤
          6 * (μ + L) := by
        have hper : ∀ σ : Equiv.Perm (ZMod 3),
            (∑ α : Fin s → ZMod 3,
              if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) ≤
            μ + L := by
          intro σ
          have hnf' : ¬ flatGrid h n (fun e0 => σ.symm (x e0)) := fun hf' =>
            hnf ((flatGrid_perm_iff h n σ x).mp hf')
          unfold flatGrid at hnf'
          push Not at hnf'
          rcases hnf' with ⟨i0, j0, hne0⟩
          have hck_lt : j0.val / Bch < K := by
            have h1 : j0.val < K * Bch := lt_of_lt_of_le j0.isLt hcover
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
          let ck0 : Fin K := ⟨j0.val / Bch, hck_lt⟩
          have hr_lt : (j0.val % Bch) / s < L := by
            have h1 : j0.val % Bch < s * L := Nat.mod_lt j0.val (by omega)
            exact Nat.div_lt_of_lt_mul h1
          let r0 : Fin L := ⟨(j0.val % Bch) / s, hr_lt⟩
          let u0 : Fin s := ⟨(j0.val % Bch) % s, Nat.mod_lt _ hs⟩
          have hj0_eq : ck0.val * (s * L) + r0.val * s + u0.val = j0.val := by
            dsimp only [ck0, r0, u0]
            have h1 : s * ((j0.val % Bch) / s) + (j0.val % Bch) % s = j0.val % Bch := Nat.div_add_mod (j0.val % Bch) s
            have h2 : Bch * (j0.val / Bch) + j0.val % Bch = j0.val := Nat.div_add_mod j0.val Bch
            have h3 : (j0.val / Bch) * (s * L) = Bch * (j0.val / Bch) := by dsimp only [Bch]; ring
            have h4 : ((j0.val % Bch) / s) * s = s * ((j0.val % Bch) / s) := Nat.mul_comm _ _
            omega
          have hcoeff_ne : e (c2DefectVec h n s L K (fun e0 => σ.symm (x e0)) i0 ck0 r0) ≠ 0 := by
            intro h0
            have hvec0 : c2DefectVec h n s L K (fun e0 => σ.symm (x e0)) i0 ck0 r0 = vecZero :=
              e.injective (h0.trans he0.symm)
            have hu := congrFun hvec0 u0
            unfold c2DefectVec vecZero at hu
            have hj0_lt : ck0.val * (s * L) + r0.val * s + u0.val < n := by rw [hj0_eq]; exact j0.isLt
            simp only [hj0_lt, ↓reduceDIte] at hu
            have hjFin : (⟨ck0.val * (s * L) + r0.val * s + u0.val, hj0_lt⟩ : Fin n) = j0 := Fin.ext hj0_eq
            rw [hjFin] at hu
            apply hne0
            calc σ.symm (x (Sum.inl (i0.castSucc, j0))) + σ.symm (x (Sum.inr (i0, j0.succ)))
                = (σ.symm (x (Sum.inl (i0.castSucc, j0))) + σ.symm (x (Sum.inr (i0, j0.succ))) -
                    σ.symm (x (Sum.inr (i0, j0.castSucc))) - σ.symm (x (Sum.inl (i0.succ, j0)))) +
                  (σ.symm (x (Sum.inl (i0.succ, j0))) + σ.symm (x (Sum.inr (i0, j0.castSucc)))) := by ring
              _ = 0 + (σ.symm (x (Sum.inl (i0.succ, j0))) + σ.symm (x (Sum.inr (i0, j0.castSucc)))) := by rw [hu]
              _ = σ.symm (x (Sum.inl (i0.succ, j0))) + σ.symm (x (Sum.inr (i0, j0.castSucc))) := zero_add _
          let coeffs : Fin L → KF := fun r => e (c2DefectVec h n s L K (fun e0 => σ.symm (x e0)) i0 ck0 r)
          have hroots := nonzero_poly_roots_le coeffs ⟨r0, hcoeff_ne⟩
          let T := Finset.univ.filter (fun α : Fin s → ZMod 3 =>
            execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) = true)
          have hT_le : T.card ≤ L := by
            have hsub : T.card ≤ (Finset.univ.filter (fun aK : KF => ∑ r : Fin L, coeffs r * aK ^ r.val = 0)).card := by
              refine Finset.card_le_card_of_injOn (fun α => e α) ?_ (fun _ _ _ _ hEq => e.injective hEq)
              intro α hα
              have hok : execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) = true :=
                (Finset.mem_filter.mp hα).2
              rw [progCase2_spec h n s L K hs hcover e c he0 he1 heAdd heSub heMul] at hok
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok i0 ck0⟩
            exact le_trans hsub hroots
          have hsum_eq : (∑ α : Fin s → ZMod 3,
              if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) =
              μ + T.card := by
            have hrew : ∀ α : Fin s → ZMod 3,
                (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) then 2 else 1) =
                1 + (if execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) = true then 1 else 0) := fun α => by
              cases execProg (fun e0 => σ.symm (x e0)) α (progCase2 h n s L K hs c) (fun _ => false) (ok2 s K) <;> simp
            simp_rw [hrew]
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hcardV,
              ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          omega
        calc _ ≤ ∑ _σ : Equiv.Perm (ZMod 3), (μ + L) := Finset.sum_le_sum fun σ _ => hper σ
          _ = 6 * (μ + L) := by simp [Finset.sum_const, card_perm_zmod3]
      omega

lemma card_filter_fintype_eq {α : Type*} (ft1 ft2 : Fintype α) (p : α → Prop)
    (dp1 dp2 : DecidablePred p) :
    (@Finset.filter α p dp1 (@Finset.univ α ft1)).card =
    (@Finset.filter α p dp2 (@Finset.univ α ft2)).card := by
  cases Subsingleton.elim ft1 ft2
  exact card_filter_eq_of_iff dp1 dp2 (fun _ => Iff.rfl)

end Case2Layer

end PEqualNP.Outside.L_pcx_692_aux

theorem PEqualNP.Outside.L_pcx_692 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ h n B : ℕ, 0 < n → n ≤ h → 6 ≤ B →
  let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
  let key : E → ℕ := Sum.elim
    (fun z => z.1.val*(2*n+1)+z.2.val)
    (fun z => z.1.val*(2*n+1)+n+z.2.val)
  let flat := fun x : E → ZMod 3 => ∀ (i : Fin h) (j : Fin n),
    x (Sum.inl (i.castSucc,j)) + x (Sum.inr (i,j.succ)) =
      x (Sum.inl (i.succ,j)) + x (Sum.inr (i,j.castSucc))
  ∃ (a m D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
      (bag : Fin m → Finset (E ⊕ Fin a)) (mark : E → Fin m),
    0 < D ∧ D ≤ B ∧ D ≤ 6*n ∧
    (∀ v, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ C) ∧
    (h+1)*n+h*(n+1)+a+G.edgeFinset.card+m ≤ C*(h+1)*(n+1)*(1+Nat.log 3 (n+1)) ∧
    (∀ j, (bag j).card ≤ C*(1+Nat.log 3 (n+1)+n/B)) ∧
    (∀ v, ∃ j, v ∈ bag j) ∧
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    Function.Injective mark ∧ (∀ i j, key i < key j → mark i < mark j) ∧
    (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
    ∀ x : E → ZMod 3,
      let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
      (flat x → F = 2*D) ∧ (¬ flat x → D ≤ F ∧ 4*F ≤ 5*D)
:= by
  refine ⟨100000, Nat.succ_pos 99999, fun h n B hn hnh hB => ?_⟩
  by_cases hsmall : n < 9 ∨ B < 54
  · obtain ⟨a, m, D, G, bag, mark, hD0, hDB, hDn, hdeg, hedge, hbag, hcov, hadj, hrun, hinj, hmono, hinl, hcnt⟩ :=
      PEqualNP.Outside.L_pcx_692_aux.case1_solve h n B hn hnh hB hsmall
    refine ⟨a, m, D, G, bag, mark, hD0, hDB, hDn,
      fun v => hdeg (fun a b => Classical.propDecidable (G.Adj a b)) v,
      hedge _, hbag, hcov, hadj, hrun, hinj, hmono, hinl, fun x => ?_⟩
    have hF := PEqualNP.Outside.L_pcx_692_aux.card_filter_fintype_eq
      (@Pi.instFintype (Fin a) (fun _ => ZMod 3) (fun a_2 b => Classical.propDecidable (a_2 = b))
        (Fin.fintype a) (fun _ => ZMod.fintype 3))
      (@Pi.instFintype (Fin a) (fun _ => ZMod 3) (instDecidableEqFin a)
        (Fin.fintype a) (fun _ => ZMod.fintype 3))
      (fun y : Fin a → ZMod 3 => ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)
      (fun y => Classical.propDecidable _) (fun y => Classical.propDecidable _)
    have ⟨hf, hnf⟩ := hcnt x (fun y => Classical.propDecidable _)
    dsimp only
    rw [hF]
    exact ⟨hf, hnf⟩
  · have hboth := not_or.mp hsmall
    have hn9 : 9 ≤ n := Nat.le_of_not_lt hboth.1
    have hB54 : 54 ≤ B := Nat.le_of_not_lt hboth.2
    obtain ⟨a, m, D, G, bag, mark, hD0, hDB, hDn, hdeg, hedge, hbag, hcov, hadj, hrun, hinj, hmono, hinl, hcnt⟩ :=
      PEqualNP.Outside.L_pcx_692_aux.case2_solve h n B hn9 hnh hB54
    refine ⟨a, m, D, G, bag, mark, hD0, hDB, hDn,
      fun v => hdeg (fun a b => Classical.propDecidable (G.Adj a b)) v,
      hedge _, hbag, hcov, hadj, hrun, hinj, hmono, hinl, fun x => ?_⟩
    have hF := PEqualNP.Outside.L_pcx_692_aux.card_filter_fintype_eq
      (@Pi.instFintype (Fin a) (fun _ => ZMod 3) (fun a_2 b => Classical.propDecidable (a_2 = b))
        (Fin.fintype a) (fun _ => ZMod.fintype 3))
      (@Pi.instFintype (Fin a) (fun _ => ZMod 3) (instDecidableEqFin a)
        (Fin.fintype a) (fun _ => ZMod.fintype 3))
      (fun y : Fin a → ZMod 3 => ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)
      (fun y => Classical.propDecidable _) (fun y => Classical.propDecidable _)
    have ⟨hf, hnf⟩ := hcnt x (fun y => Classical.propDecidable _)
    dsimp only
    rw [hF]
    exact ⟨hf, hnf⟩
