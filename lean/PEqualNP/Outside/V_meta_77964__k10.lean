import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77964__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def dom_n0 : Nat := 0xcccc00000000
def goal_n0 : Nat := 0xeaaac880e0a00000
def roots_n0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n1 : Nat := 0xcccccccc00000000
def goal_n1 : Nat := 0xeaaac880e0a00000
def roots_n1 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n2 : Nat := 0xcccc0000cccc
def goal_n2 : Nat := 0xeaaac880e0a00000
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n3 : Nat := 0x88008800880088
def goal_n3 : Nat := 0xeaaac880e0a00000
def roots_n3 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n4 : Nat := 0xcc00cc00cc00cc
def goal_n4 : Nat := 0xeaaac880e0a00000
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n5 : Nat := 0x8888888888888888
def goal_n5 : Nat := 0xeaaac880e0a00000
def roots_n5 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n6 : Nat := 0xcccccccccccccccc
def goal_n6 : Nat := 0xeaaac880e0a00000
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n7 : Nat := 0xffff00000000
def goal_n7 : Nat := 0xeaaac880e0a00000
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def dom_n8 : Nat := 0xffffffff00000000
def goal_n8 : Nat := 0xeaaac880e0a00000
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_n9 : Nat := 0xff00ff00ff00ff00
def goal_n9 : Nat := 0xeaaac880e0a00000
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n10 : Nat := 0xffff0000ffff
def goal_n10 : Nat := 0xeaaac880e0a00000
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n11 : Nat := 0xaa00aa00aa00aa
def goal_n11 : Nat := 0xeaaac880e0a00000
def roots_n11 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n12 : Nat := 0xff00ff00ff00ff
def goal_n12 : Nat := 0xeaaac880e0a00000
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n13 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_n13 : Nat := 0xeaaac880e0a00000
def roots_n13 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_n14 : Nat := 0xffff0000ffff0000
def goal_n14 : Nat := 0xeaaac880e0a00000
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_n15 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_n15 : Nat := 0xeaaac880e0a00000
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaaac880e0a00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n0
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (38, 39), (38, 46), (42, 43), (42, 46)]
def r1sG : List Nat := [35, 35, 38, 38, 42, 42]
def r2sG : List Nat := [39, 43, 39, 46, 43, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n0.map (· &&& dom_n0)
def goalM : Nat := goal_n0 &&& dom_n0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcee0398e
  | 3, 0 => 0xcee0398e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000888800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n0 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n0 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n0 goalM u ys) : RunD dom_n0 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n0 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n0 roots_n0 goal_n0 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n0 goal_n0 := by
    have h0 : isConstB dom_n0 goal_n0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n0

theorem low_n0 : Lower dom_n0 roots_n0 goal_n0 4 := S_n0.noCircuit

theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_n0
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 7, 39)] (by decide +kernel) (by decide +kernel) low_n0
namespace S_n3
def pairsG : List (Nat × Nat) := [(7, 23), (7, 39), (19, 23), (19, 51), (35, 39), (35, 51)]
def r1sG : List Nat := [7, 7, 19, 19, 35, 35]
def r2sG : List Nat := [23, 39, 23, 51, 39, 51]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x10becfb5
  | 3, 0 => 0x10becfb5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880000000000000000000000000000000000000000000000000000000000880000008800000000000000000000000000000000000000000000000000000080008000800080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n3 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n3 goalM u ys) : RunD dom_n3 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n3 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n3 roots_n3 goal_n3 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n3 goal_n3 := by
    have h0 : isConstB dom_n3 goal_n3 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n3

theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 4 := S_n3.noCircuit

theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 22, 23)] (by decide +kernel) (by decide +kernel) low_n3
theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 35, 43)] (by decide +kernel) (by decide +kernel) low_n3
namespace S_n6
def pairsG : List (Nat × Nat) := [(7, 23), (7, 39), (11, 43), (14, 30), (14, 46), (15, 31), (15, 47), (19, 23), (19, 51), (22, 23), (22, 30), (26, 30), (27, 31), (27, 59), (35, 39), (35, 43), (35, 51), (38, 39), (38, 46), (42, 43), (42, 46), (50, 51), (54, 55), (54, 62), (58, 59), (58, 62)]
def r1sG : List Nat := [7, 7, 11, 14, 14, 15, 15, 19, 19, 22, 22, 26, 27, 27, 35, 35, 35, 38, 38, 42, 42, 50, 54, 54, 58, 58]
def r2sG : List Nat := [23, 39, 43, 30, 46, 31, 47, 23, 51, 23, 30, 30, 31, 59, 39, 43, 51, 39, 46, 43, 46, 51, 55, 62, 59, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n6.map (· &&& dom_n6)
def goalM : Nat := goal_n6 &&& dom_n6
def NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 34
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe1706061c95054de
  | 4, 0 => 0xe3e23216e041ea28dfb80987d7da89c4c2c07242ac85fc0aaaa066bfa8c9f7fea4d001734e086667
  | 5, 0 => 0xeab9d9cfe057552bdad0a36dd938a259d7438eead4a5f84acbdef68ec8b015cec1081b68b630039aabe0a1d19fbe22249e6b9a289b58154693e21bca9394be8d9029520f8d43463d81eb39d6819a7dfb6d822be15af23ac94a69ae3e40987d923f17b3282f5878482eeffd9f29e7b1e02912aee710c046190e6fb99f089ea93102d2aa05007544e0
  | 6, 0 => 0xdad0a36dd4898dc3b630039aa5998c27a15afe1f9510ff9c89e23c65878b2faf7120178b5751dfd54557b248312306390828a3f5
  | 7, 0 => 0xd4898dc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c00000000000000000000000000000000000000000000000000000000080808080808080800000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000000c000c000c000c0000000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000c0c00000c0c000000000000000000000000000000000000000000000000000000cc000000cc00000000000000000000000000000000000000000000000000000000cccccccc
  | 0, 1 => 0x8888808088888080000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000080808080000000000000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 2 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c0c000c0c0c000000000000000000000000000000000000000000000000000888888888888888800000000000000000000000000000000000000000000000088888888000000000000000000000000000000000000000000000000000000008888888088888880
  | 0, 3 => 0xcccc0000cccc0000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0ccc0cc00cc00000000000000000000000000000000000000000000000000ccc0ccc000000000000000000000000000000000000000000000000000000000cc88cc80cc88cc80000000000000000000000000000000000000000000000000cc80cc80cc80cc80000000000000000000000000000000000000000000000000cc80cc80cc00cc00000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c
  | 0, 4 => 0xccccccc0cccc0000000000000000000000000000000000000000000000000000ccccccc000000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc8080cccc0000000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c
  | 0, 5 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa5f69648d75924
  | 4, 0, 0 => 0x99f5d549697d755057d759449697d95525a5f69545697db55258d755245699d75525a615d549697d758e5
  | 5, 0, 0 => 0xa5f5d54866a5f5d65526a5f69548e601f5d5280501f5521405a5f5d54d26a5f5d54846a5f5d544e60298d75525a627d75526a5f5d54876a5f5d548960295d22035a5f5d548c6a5f5d548b6a5f5d548d6
  | 5, 0, 1 => 0x297d748850295d52835a687d75526a5f6175526a5f5d5482602955214357d75544916a5f5d548860297d72885a635d55126a5f5d548f60297d22055a607d75526a5f5d5481601f5d22005a5f7575526
  | 5, 0, 2 => 0x297da5525a5f7175526
  | 6, 0, 0 => 0x297d748850297d75525a5f5d548860297d754a5a5f79755260297d5485501f5d54805a5f5d54916a657d75526a5f5d548e6a5f5d55126a647d755260295d54835
  | 7, 0, 0 => 0x297d75525
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x339c000000000000000000000000000000000000000000000000000000000000001f1840000000000000000000000000000000000000000000000000000000000e7c783000000000000000000000000000000000000000000000000000000000021c18000000000000000000000000000000000000000000000000000000000001fc07f000000000000000000000000000000000000000000000000000000000019c004000000000000000000000000000000000000000000000000000000000007c0030000000000000000000000000000000000000000000000000000000000003fff
  | 0, 1 => 0x31e3000000000000000000000000000000000000000000000000000000000000006300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff9c0000000000000000000000000000000000000000000000000000000003fe3fff0000000000000000000000000000000000000000000000000000000003fe0e18000000000000000000000000000000000000000000000000000000000339ffff000000000000000000000000000000000000000000000000000000000339f984
  | 0, 2 => 0x318387c0000000000000000000000000000000000000000000000000000000000c7c67b0000000000000000000000000000000000000000000000000000000000c6067b0000000000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000000000000000000000000000000c00678000000000000000000000000000000000000000000000000000000000001f1e7000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000031e7
  | 0, 3 => 0x3e03f800000000000000000000000000000000000000000000000000000000003de3e7f0000000000000000000000000000000000000000000000000000000003de387c0000000000000000000000000000000000000000000000000000000003de000000000000000000000000000000000000000000000000000000000000031839ff000000000000000000000000000000000000000000000000000000000318387f000000000000000000000000000000000000000000000000000000000318387c000000000000000000000000000000000000000000000000000000000339f9fc
  | 0, 4 => 0x3fe3f800000000000000000000000000000000000000000000000000000000003fe00000000000000000000000000000000000000000000000000000000000003f83ffc0000000000000000000000000000000000000000000000000000000003e63ffb0000000000000000000000000000000000000000000000000000000003e63f800000000000000000000000000000000000000000000000000000000003e03fe30000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003f9ff84
  | 0, 5 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003fe3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x129a104000000000000000000000000000000000000000000000000000000000129a1040000000000000000000000000000000000000000000000000000000000634383000000000000000000000000000000000000000000000000000000000021010000000000000000000000000000000000000000000000000000000000001ec056000000000000000000000000000000000000000000000000000000000008800400000000000000000000000000000000000000000000000000000000000240020000000000000000000000000000000000000000000000000000000000001ea9
  | 0, 1 => 0x16373e300000000000000000000000000000000000000000000000000000000004252e300000000000000000000000000000000000000000000000000000000004240420000000000000000000000000000000000000000000000000000000003bdad1c0000000000000000000000000000000000000000000000000000000002941eb90000000000000000000000000000000000000000000000000000000002940c18000000000000000000000000000000000000000000000000000000000129bfad000000000000000000000000000000000000000000000000000000000129a104
  | 0, 2 => 0x39cbc7c0000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000002d65efb0000000000000000000000000000000000000000000000000000000002d640520000000000000000000000000000000000000000000000000000000002d41ef900000000000000000000000000000000000000000000000000000000016bf3e700000000000000000000000000000000000000000000000000000000016be14600000000000000000000000000000000000000000000000000000000016bf3e7
  | 0, 3 => 0x3e13fa90000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003defc7e0000000000000000000000000000000000000000000000000000000003dee0560000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003defeff0000000000000000000000000000000000000000000000000000000003defc7e0000000000000000000000000000000000000000000000000000000003bdbd7c
  | 0, 4 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003ffe1560000000000000000000000000000000000000000000000000000000003fdbffd0000000000000000000000000000000000000000000000000000000003f77ffb0000000000000000000000000000000000000000000000000000000003f77ffb0000000000000000000000000000000000000000000000000000000003e37feb0000000000000000000000000000000000000000000000000000000003e37feb0000000000000000000000000000000000000000000000000000000003e9bfad
  | 0, 5 => 0x3ffe1560000000000000000000000000000000000000000000000000000000003ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 89
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd592bc27d4898dc3d43b5cd0d04e2554c43a22c9c286b1f0c1a54a0dbeea9a3bb55af2689b401e3166538c20490d685430aee2893061293513efd866
  | 5, 0 => 0xafaaa75fa91e28a2a91c36d2a5998c27a15afe1f9eba17f797ed9c9d971524a59510ff9c93c9f8a28fabc98e8cd1f14189e23c65878b2faf846bc21d83b557a8818ef6a580bb4b1b809495a07904c36d782ae72176fea16076f40a49736b75367120178b6ed954236e4005e66be88f006a2d1040680c43ab6699e4166620fe0063fd632d63e21ce763592dd55d95387b5c725a905aaee2d8580f03b75751dfd55023401447545a224557b24841d2cc784012dc1e3fe4b40c3faa3cad38c66a51359bd0ee3385fd29336e63e431230639306adff72ecd9f7b2b8da6e42b82a0412b1e498d1fe5aeb71f187b5d0d99ab790cb6348008c1a3520828a3f503333477
  | 5, 1 => 0xfc08a86efa243fd0f56e7433f2627bcfeebd4c07ec29f245ea229956e9f06f06e7d3fc5fe3bcaccbe1ad77a8dfd849eed64872add63f1c46d4898dc3c9e9593cc3a11293c18c07f7c1337531bef224eebeb4f647bd815297bd0cd7d5b4ba76d7b1a7d2da
  | 6, 0 => 0xec29f245c1337531b4ba76d7a91c36d297ed9c9d846bc21d83b557a8809495a0782ae7216e4005e66a2d1040680c43ab6699e4165d95387b5aaee2d847545a222b8da6e403333477
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10000000000000000000000000300000000000030000000000001000000000000000000000411030000000041103000000000000200000000c5100000000004110300000000c510000000000c510000000000000000000000000002
  | 5, 0 => 0x20000000000005000000000000100000000000030000000000002000000000000100000000000030000000000003000000000000200000000000000000000000005000000000000000000000000030000000000002000000000000200000000c0101000000000000300000000000010000000000001000000000000000000000000020000000000000000000000000300000000000030000000000001000000000000300000000000000000000000000000000000000000000000000010000000000001
  | 5, 1 => 0x100000000000040000000000000000000000000300000000000020000000000004000000000000100000000000010000000000002000000000000500000000000000000000000002000000000000000000000000000000000000002000000000000300000000c5100000000000000100000000000030000000000005000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000005
  | 5, 2 => 0xc410100000000411030000000000002000000000000400000000401020000000000002000000000000300000000c010200000000000010000000000000000000000000200000000000030000000000000000000000000200000000000000000000085103000000000000100000000c91000000000000000000000000000000000000000040000000000004000000000000200000000000000000000000000
  | 6, 0 => 0x200000000000000000000000000000000000000000000000000010000000000003000000000000300000000000030000000000000000000000000200000000000010000000000000000000000000100000000000010000000000002000000000000200000000000010000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 5 s ws hint
  | 1 => checkCutEntry dom_n2 roots_n2 5 s ws hint
  | 2 => checkCutEntry dom_n4 roots_n4 5 s ws hint
  | 3 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 4 => checkCutEntry dom_n0 roots_n0 4 s ws hint
  | 5 => checkCutEntry dom_n3 roots_n3 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n6 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n6 goalM u ys) : RunD dom_n6 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split (range_split z5_0 z5_16) z5_32)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n6 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n6 roots_n6 goal_n6 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n6 goal_n6 := by
    have h0 : isConstB dom_n6 goal_n6 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n6

theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 8 := S_n6.noCircuit

theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_n0
namespace S_n8
def pairsG : List (Nat × Nat) := [(33, 49), (35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 35, 35, 35, 37, 37, 38, 38, 41, 41, 42, 42, 44, 45, 45, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [49, 39, 43, 51, 39, 53, 39, 46, 43, 57, 43, 46, 46, 47, 61, 49, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 3 => 3
  | 4 => 11
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda3dd05595911460211c9df7
  | 4, 0 => 0xe53f1d99d4844b95d3bccb57c445a4ddb9fc91c092b488cb581ac97547deea9108846f4a075ad50f042d835d
  | 5, 0 => 0xec3bca35c5ee96e7b393d88aaa8f4c3ca716f0c195a507ef8ec3435845025efc3bd8c2aa2dbe9135048b280d009e3c06
  | 6, 0 => 0xbe37fa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c800000000000000000000000000000000000000000000000000000000c8c0c8c000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff00000000
  | 0, 1 => 0xfa00fa0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0a0f0a000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccc0ccc000000000000000000000000000000000000000000000000000000000cc88cc8800000000000000000000000000000000000000000000000000000000cc80cc8000000000
  | 0, 2 => 0xffff555500000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffa0ffa000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000faf0faf000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb39054b31454b48c54
  | 4, 0, 0 => 0x5a505956d472c8b67b9655b4dcb2ada4e3956d2728ab6939255b558b2ada5158d6d26acab7939655
  | 5, 0, 0 => 0xb49cb281816939625b49cc595ad272ca26b524e595ad272ca16059cb2816d5939656b4a2e595ad272ca46b49cb28d81692ca15
  | 6, 0, 0 => 0x16939655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00ce00000000000000000000000000000000000000000000000000000000000c00c0000000000000000000000000000000000000000000000000000000000000633f000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000000000000000000000000000000000000060300000000000000000000000000000000000000000000000000000000001ff9cc00000000000000000000000000000000000000000000000000000000000718f0f00000000000000000000000000000000000000000000000000000000000f80ff
  | 0, 1 => 0x180730000000000000000000000000000000000000000000000000000000000018e70f00000000000000000000000000000000000000000000000000000000001807030000000000000000000000000000000000000000000000000000000000180700000000000000000000000000000000000000000000000000000000000006d0cce00000000000000000000000000000000000000000000000000000000006c0cc00000000000000000000000000000000000000000000000000000000000600c0e0000000000000000000000000000000000000000000000000000000000600c00
  | 0, 2 => 0x1ff9cc00000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001fe7ff00000000000000000000000000000000000000000000000000000000001f07f3f0000000000000000000000000000000000000000000000000000000001f07f300000000000000000000000000000000000000000000000000000000001f07f0000000000000000000000000000000000000000000000000000000000018e73ff00000000000000000000000000000000000000000000000000000000018e73f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16d3dde00000000000000000000000000000000000000000000000000000000016c3dd60000000000000000000000000000000000000000000000000000000000b7e77f0000000000000000000000000000000000000000000000000000000000b0670400000000000000000000000000000000000000000000000000000000008660720000000000000000000000000000000000000000000000000000000001481880000000000000000000000000000000000000000000000000000000000031870d000000000000000000000000000000000000000000000000000000000007807b
  | 0, 1 => 0x1f87f840000000000000000000000000000000000000000000000000000000001ce78f20000000000000000000000000000000000000000000000000000000001ce78f20000000000000000000000000000000000000000000000000000000001c8788000000000000000000000000000000000000000000000000000000000016d3dde00000000000000000000000000000000000000000000000000000000016c3dd600000000000000000000000000000000000000000000000000000000016d3dde00000000000000000000000000000000000000000000000000000000016c3dd6
  | 0, 2 => 0x1ffdaa90000000000000000000000000000000000000000000000000000000001ffc2290000000000000000000000000000000000000000000000000000000001fe7ff60000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001fe7ff60000000000000000000000000000000000000000000000000000000001f87f840000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001fe7ff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbe37fa2f5a6d25b80c4f4637
  | 5, 0 => 0xfa75eb75e9a78c85d4369f1ac3c729e0be37fa2fb433ea05b0753b33ae66e97999ff52cb903cc33f79aa470971399c1b656bd49063faa34d57ee725237e8d8272f061eb41f3caa08153c135015328dd80b87d7e600fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 1 => checkCutEntry dom_n1 roots_n1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n8 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n8 goalM u ys) : RunD dom_n8 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n8 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n8 roots_n8 goal_n8 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n8 goal_n8 := by
    have h0 : isConstB dom_n8 goal_n8 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n8

theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 7 := S_n8.noCircuit

namespace S_n9
def pairsG : List (Nat × Nat) := [(11, 43), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (25, 29), (25, 57), (26, 30), (27, 31), (27, 59), (28, 29), (28, 30), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [11, 13, 14, 14, 15, 15, 25, 25, 26, 27, 27, 28, 28, 41, 41, 42, 42, 44, 45, 45, 56, 58, 58, 60, 60]
def r2sG : List Nat := [43, 29, 30, 46, 31, 47, 29, 57, 30, 31, 59, 29, 30, 43, 57, 43, 46, 46, 47, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n9.map (· &&& dom_n9)
def goalM : Nat := goal_n9 &&& dom_n9
def NN : Nat → Nat
  | 4 => 31
  | 5 => 31
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa61c119ee976799ed19b7ece90250dce691ee75e12ec7c4e054d00fdd61a183d9129671b083073aa73fe204a01b08b19f9ace2b96a5fa5a9655c904814ff729787023b969f47a2762decbcc621449166098a60c541fb3af504b960e4bcca58d477ab63e39432f75320244d930ada79f2a0588a9285059c11d03c949
  | 5, 0 => 0xf4bf4b31ea8598c9d9129671ce6e74ccbd718b95a2d3820890ae1cda738457f572c90e946eb618ee6e69792d6c570b8d5ff904b85f37eb865e4c709a5b8408934dfe97dd4bdd62d04b88a9024afea8ad48992d77478019d03a17464a39952a31203fcfad1e8c6bf619f5616b135e80ec0fa4afb40d66d9a706cd6aa0
  | 6, 0 => 0xd9129671
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 1 => 0xcc000000cc000000000000000000000000000000000000000000000000000000c800c800c800c800000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000aa00aa00a000a000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa008800aa008800
  | 0, 2 => 0xee00cc00ee00cc00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000000000000000000000000000000000000000000000000000cc00cc00c000c000000000000000000000000000000000000000000000000000cc00cc0000000000
  | 0, 3 => 0xfa000000fa000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000f0000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f000c000f000c000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee0000000000
  | 0, 4 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff000000f0000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000fa00fa0000000000
  | 0, 5 => 0xff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00cc00ff000000000000000000000000000000000000000000000000000000ff00cc0000000000
  | 0, 6 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb26792316c99e5cc5b25793317191e4cc5b29793316c99e6455b6679325667984cc5be6793316c99e5535b26853316899e4cc5ba6790316c7de4cc5b26791316c9a334c5
  | 4, 0, 1 => 0x2c99e4ca59a0793316c99e4c85b26893196c99b4cc5b277931d6c99e38c5b2b693316c99e4cc5b26513317099c4cc5b2a78f316c99e4cb5b26753316c7964cc5
  | 5, 0, 0 => 0xb6c99e4cc6b2679a4cc6b2679334c6bac99e4cc6b267994cc6b267933096b267933026b2691e4cc602c99e3035b267933046b2689e4cc6b267933066b267933076b2a99e4cc6c6c99e4cc602c99e4c45
  | 5, 0, 1 => 0x2c793301502c993302502c99e4cc5b2679c4cc6b267933006b267933016b267933036b2b99e4cc6b2679340c6b267933cc6b2799e4cc6c2c99e4cc60267933005b267933056b268de4cc6
  | 6, 0, 0 => 0x2c99e4cc5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6c000000000000000000000000000000000000000000000000000000000000c003200000000000000000000000000000000000000000000000000000000000006310000000000000000000000000000000000000000000000000000000001f3990c00000000000000000000000000000000000000000000000000000000019e78c2000000000000000000000000000000000000000000000000000000000071e7c100000000000000000000000000000000000000000000000000000000000fe03f0000000000000000000000000000000000000000000000000000000000001fff
  | 0, 1 => 0x600700000000000000000000000000000000000000000000000000000000000000063d000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000c66f300000000000000000000000000000000000000000000000000000000000c66c000000000000000000000000000000000000000000000000000000000000c603200000000000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000000000000000000000000000000006f1
  | 0, 2 => 0x6187fd00000000000000000000000000000000000000000000000000000000006007c000000000000000000000000000000000000000000000000000000000000c66ff00000000000000000000000000000000000000000000000000000000000c003e000000000000000000000000000000000000000000000000000000000061873d0000000000000000000000000000000000000000000000000000000000618700000000000000000000000000000000000000000000000000000000000061803c0000000000000000000000000000000000000000000000000000000000618000
  | 0, 3 => 0x1801ec000000000000000000000000000000000000000000000000000000000018e183e00000000000000000000000000000000000000000000000000000000018e180000000000000000000000000000000000000000000000000000000000018e0000000000000000000000000000000000000000000000000000000000000180183c000000000000000000000000000000000000000000000000000000000180180000000000000000000000000000000000000000000000000000000000006de7ff00000000000000000000000000000000000000000000000000000000006de000
  | 0, 4 => 0x1fc7ff30000000000000000000000000000000000000000000000000000000001f01fc00000000000000000000000000000000000000000000000000000000001f018000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000001ef9f3f00000000000000000000000000000000000000000000000000000000018e7eff00000000000000000000000000000000000000000000000000000000018e783e00000000000000000000000000000000000000000000000000000000018e6000
  | 0, 5 => 0x1fff8000000000000000000000000000000000000000000000000000000000001ffe73d0000000000000000000000000000000000000000000000000000000001ffe6f30000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001fe1ffe0000000000000000000000000000000000000000000000000000000001f19ffd0000000000000000000000000000000000000000000000000000000001f19fc00000000000000000000000000000000000000000000000000000000001f18000
  | 0, 6 => 0x1ffffc00000000000000000000000000000000000000000000000000000000001fff83e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb84ed200000000000000000000000000000000000000000000000000000000008c0a72000000000000000000000000000000000000000000000000000000000024a631000000000000000000000000000000000000000000000000000000000143110c00000000000000000000000000000000000000000000000000000000009848c2000000000000000000000000000000000000000000000000000000000030e481000000000000000000000000000000000000000000000000000000000007a0290000000000000000000000000000000000000000000000000000000000001b56
  | 0, 1 => 0x1601714000000000000000000000000000000000000000000000000000000000167b73d000000000000000000000000000000000000000000000000000000000147133c0000000000000000000000000000000000000000000000000000000000bceef30000000000000000000000000000000000000000000000000000000000bceef30000000000000000000000000000000000000000000000000000000000bceef30000000000000000000000000000000000000000000000000000000000bce4a10000000000000000000000000000000000000000000000000000000000bceef3
  | 0, 2 => 0x1ffffff0000000000000000000000000000000000000000000000000000000001f85fd60000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001cf1b7e000000000000000000000000000000000000000000000000000000000167b73d000000000000000000000000000000000000000000000000000000000167b73d000000000000000000000000000000000000000000000000000000000167b73d000000000000000000000000000000000000000000000000000000000167a429
  | 0, 3 => 0x1f85fd60000000000000000000000000000000000000000000000000000000001cf1b7e0000000000000000000000000000000000000000000000000000000001cf1b7e0000000000000000000000000000000000000000000000000000000001cf00280000000000000000000000000000000000000000000000000000000001cf1b7e0000000000000000000000000000000000000000000000000000000001c81b560000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001ffe4a9
  | 0, 4 => 0x1fcfff70000000000000000000000000000000000000000000000000000000001f85fd60000000000000000000000000000000000000000000000000000000001f85fd60000000000000000000000000000000000000000000000000000000001f844800000000000000000000000000000000000000000000000000000000001efbf7f0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001ffe4a9
  | 0, 5 => 0x1ffffff0000000000000000000000000000000000000000000000000000000001fff7bd0000000000000000000000000000000000000000000000000000000001ffeefb0000000000000000000000000000000000000000000000000000000001ffe4a90000000000000000000000000000000000000000000000000000000001ff5ffe0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000001ffe4a9
  | 0, 6 => 0x1ffffff0000000000000000000000000000000000000000000000000000000001ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 50 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 50 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 50 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n9 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n9 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n9 goalM u ys) : RunD dom_n9 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n9 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n9 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n9 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n9 roots_n9 goal_n9 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n9 goal_n9 := by
    have h0 : isConstB dom_n9 goal_n9 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n9

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 7 := S_n9.noCircuit

theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 37, 39)] (by decide +kernel) (by decide +kernel) low_n2
theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 37, 39)] (by decide +kernel) (by decide +kernel) low_n3
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 20, 21)] (by decide +kernel) (by decide +kernel) low_n11
theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 37, 39)] (by decide +kernel) (by decide +kernel) low_n5
namespace S_n14
def pairsG : List (Nat × Nat) := [(17, 21), (17, 49), (19, 23), (19, 51), (20, 21), (22, 23), (22, 30), (25, 29), (25, 57), (26, 30), (27, 31), (27, 59), (28, 29), (28, 30), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [17, 17, 19, 19, 20, 22, 22, 25, 25, 26, 27, 27, 28, 28, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [21, 49, 23, 51, 21, 23, 30, 29, 57, 30, 31, 59, 29, 30, 49, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n14.map (· &&& dom_n14)
def goalM : Nat := goal_n14 &&& dom_n14
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc67ec98e
  | 4, 0 => 0x6eb47690
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xac84
  | 4, 0, 0 => 0x58d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000f83f800000000000000000000000000000000000000000000000000000000000c730700000000000000000000000000000000000000000000000000000000000368e6c0000000000000000000000000000000000000000000000000000000000300e000000000000000000000000000000000000000000000000000000000000000d8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc90a0000000000000000000000000000000000000000000000000000000000fc3fc00000000000000000000000000000000000000000000000000000000000e736f50000000000000000000000000000000000000000000000000000000000b6ae6c0000000000000000000000000000000000000000000000000000000000b42e4000000000000000000000000000000000000000000000000000000000005bddbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n14 goalM u ys) : RunD dom_n14 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_n14 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n14 roots_n14 goal_n14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n14 goal_n14 := by
    have h0 : isConstB dom_n14 goal_n14 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n14

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 5 := S_n14.noCircuit

namespace S_n15
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (20, 21), (22, 23), (22, 30), (28, 29), (28, 30), (37, 39), (37, 53), (38, 39), (38, 46), (44, 46), (45, 47), (45, 61), (52, 53), (54, 55), (54, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [5, 7, 7, 13, 14, 14, 15, 15, 20, 22, 22, 28, 28, 37, 37, 38, 38, 44, 45, 45, 52, 54, 54, 60, 60]
def r2sG : List Nat := [21, 23, 39, 29, 30, 46, 31, 47, 21, 23, 30, 29, 30, 39, 53, 39, 46, 46, 47, 61, 53, 55, 62, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_n15.map (· &&& dom_n15)
def goalM : Nat := goal_n15 &&& dom_n15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1e70901d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe0000000000000000000000000000000000000000000000000000000000001f01f0000000000000000000000000000000000000000000000000000000000018e18f800000000000000000000000000000000000000000000000000000000006186f600000000000000000000000000000000000000000000000000000000000c60cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe0a40000000000000000000000000000000000000000000000000000000001f85f5b0000000000000000000000000000000000000000000000000000000001cf1cf8000000000000000000000000000000000000000000000000000000000167b6f60000000000000000000000000000000000000000000000000000000000bcebcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_n15 goalM u ys) : RunD dom_n15 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_n15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_n15 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_n15 roots_n15 goal_n15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n15 goal_n15 := by
    have h0 : isConstB dom_n15 goal_n15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_n15

theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 5 := S_n15.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (11, 43), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (17, 21), (17, 49), (19, 23), (19, 51), (20, 21), (22, 23), (22, 30), (25, 29), (25, 57), (26, 30), (27, 31), (27, 59), (28, 29), (28, 30), (33, 49), (35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [5, 7, 7, 11, 13, 14, 14, 15, 15, 17, 17, 19, 19, 20, 22, 22, 25, 25, 26, 27, 27, 28, 28, 33, 35, 35, 35, 37, 37, 38, 38, 41, 41, 42, 42, 44, 45, 45, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [21, 23, 39, 43, 29, 30, 46, 31, 47, 21, 49, 23, 51, 21, 23, 30, 29, 57, 30, 31, 59, 29, 30, 49, 39, 43, 51, 39, 53, 39, 46, 43, 57, 43, 46, 46, 47, 61, 49, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 32
  | 6 => 146
  | 7 => 175
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6cab5161173d965a
  | 4, 0 => 0xcc38a1637ce0cbae7cda5afb7036a4c86a163044648895432b56a65c2ab1c34924b376800ea22bfb
  | 5, 0 => 0xfabe7806eccd8723e830f06ecfb2f4e5c37e8713be16ad4bb7fd70b6b5c71320a9b0a9b0a9498094a0216df896e5abde8b1eb8278a503b21873d55fd758dadce73972fd56e944c406e5d1f205bf78da756b82b6443de73983e4624543d28ab303647835b34e8f0cd1fab26181e212eb01577624713fd169311303dab0f68b8ab
  | 6, 0 => 0x737fbbc87033a2326eaf8fc76a9aa3d96926383868302933681866d86771f2066664c88a640c01d363a17d0b62d635ba6200c26a610d7fd15b90be9d5b6105245ab0984b5a18638059f11dcb58be01e453ddf6b4527bed3551ff294651cb805c50394ea84fa6bf544a91c9054975a998496edd7248c1a561488a599243b30a2441f9acdc414940033db536ae3d8ef22c3a9339773961e2223804fae235ddca462c3698f92a0b8bbe22e84b08218754b9208bdce31c0de4041a7509c41a23e4e4186f61b8175aba241559d79d12660aaf118ff1d51173c38a10d07a00107e35f20f2658c40d28e0190ba1b4150a4a835b0702bee0031ace7a02d85b27010db17c
  | 6, 1 => 0xe2369f7ee0221862de3db206dd31913ddaad1a9cd897d3dbd6502ba8d6158db2d453b679d42b015fd3f1d08dd19a4f64ce42ce10cdf68a72cd95b000cd3075c3ccfe4fb4cc018374ca0b8592c9f4b843c773fff3c61e2664c1fcf1b0c09107c7be5141b0bcda5fabbcae356abc8b8708bb0bd69bba4e991fb93ae56ab89f69e7b8596318b79b1d05b61ba6c0b4b7a2a0aff9a624ae65f433aa32f956a8f73c86a8bc706da88c0c3d9b3f5507993f6dd59938101a97a571be96b5604896523b1a94d36db190ac6f109002cb2e8f484b6a86f28aae81ee6e3e8019194d7e5f77847e0743087c7aabcd7ba2414b7b6b04507b298e787aa29fda774bbd2173c93cc8
  | 6, 2 => 0xfe7cd2b6fe7445b2fe5ce344f707a220f6573547f651a61cf352f4e8efc5f330ee0b0503eddea293ed1bec7fec9d2c80e91b8b52e7deac60e7a57b8ee5bc04abe5ac0face3ba76ae
  | 7, 0 => 0x553f214354468efd5403bde151eb6f8951cf1c2250c2fb595097b0594e81090f4a7a0a6d4a6446e047278a98455f9c9f4455b36c435a37d343150cc2427a21173f3f57263c6603c93be5073d3b349a643a8f44123a24f2e7367e048a3514b02734854920322658ac30ba258d30b555c42f08d3f42e58671b2d48bf9e2c9f97b12b0daa962a8cae0a25a6f816257e2e2d252bb54d22c22de421c70e0c20bd422b1fb121621f9728f917ffa30417141ea2170b347115d071291343d975130fccc612f0a69512b775c31218a7d611998ab70e2d7d2f0aa377400a70beef09f30a6707211e74066a989406694a6203fa6048038efe53022b49fd01912e3900f004a9
  | 7, 1 => 0xba704aefb8ac3875b88ed8b3b7f14337b6998fcbb5de6e4eb3904bfeb10f9881ae87b614add29ab6ab30f64ba9bd5c82a951d2b7a712857ea66218a5a5527128a5413698a237f2cba1df8aee9d60657099c5f53498cce20798a5a1e9984a092a97ed620092da9fae8ff8f5148cf792a78cb6df628bf0aebe87a0831c877488d48557ffce8541aecc84e5c7b7849141f383ed3db982867f49802b52867f7ae5ad7c7503f479a9f08c78cfbc31777ee351747788e3742f5ca16eeb756c6ea565576ce73ca56bf9a5f66aa2b008688dc0e967e86157678b520a66268a1e655c7e1063277555621b548c5f0349685dd876b95bdd42c857e4168256086e4055ae0c9f
  | 7, 2 => 0xfff6375aff7531c7fef567fefe674109fe44fb25fd3553a8fcf7db58fb42a4cffaf90bddfadfdb14f9fbd09ff97ad413f8f55e0bf8ca673af7babfbdf754edbbf5a3edcaefa2f24cee96d183ee1cd894ea991ec1e6ae2e84e323ee2be2bd26dde2738152e2298996dd132d50dbe4a4a4db0fd513d40936bbcf61c5d1cd48d2cdcd2bf6b2c9f974ecc9b77be0c8d89283c8608434c7818bd2c2859288c044fb50bfc43d5cbf313c22bedf371ebe096c9ebd0afe9dbbfd0ddfbb39ef5b
  | 8, 0 => 0xf2b48e2befab4a5ed4e7e067b399e1b19f4273b59e3652ec91c90aff901ebc418cb2aeb97f753633788102297800059d774f98c4763ff147486c63703b9030273a823f6937140a3d172ad3730b7cc43106023046
  | 9, 0 => 0x848761d0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555ffffffff00000000000000000000000000000000000000000000000000000f0fffffffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 1 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005050505ffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 2 => 0x5a5a5a5a5a5a5a5a00000000000000000000000000000000000000000000000055555f5f55555f5f00000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000050505050f0f0f0f00000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 3 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000080808080808080800000000000000000000000000000000000000000000000005f5f5f5fffffffff0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000005f5f5f5f000000000000000000000000000000000000000000000000000000005f005f005f005f00
  | 0, 4 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 0, 5 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c080c080c080c080000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafafaf0f0f0f0f000000000000000000000000000000000000000000000000afaf0f0fafaf0f0f000000000000000000000000000000000000000000000000af0faf0faf0faf0f000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 6 => 0xcc88cc80cc88cc80000000000000000000000000000000000000000000000000cc80cc80cc80cc80000000000000000000000000000000000000000000000000cc80cc80cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000c8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000c800c800c000c000
  | 0, 7 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000eca0eca0eca0eca0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccc8c8cccc0000000000000000000000000000000000000000000000000000ccc0ccc0c0c0c0c0
  | 0, 8 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f00000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000f0f0a0a000000000000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000f0f05050f0f05050000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 0, 9 => 0xfaf0faf000000000000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f5f5f555555555000000000000000000000000000000000000000000000000f5f5f5f500000000000000000000000000000000000000000000000000000000f5f55555f5f55555000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 10 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0aa00aa00
  | 0, 11 => 0xffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ff0fff0f0f0f0f0f000000000000000000000000000000000000000000000000ff0f0f0fff0f0f0f000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fafafafafafafafa
  | 0, 12 => 0xffff0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffff0f0f00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffaaffa0ffaaffa0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 0, 13 => 0xffffaa0000000000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffa0a000000000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff555555555555000000000000000000000000000000000000000000000000ffff555500000000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 0, 14 => 0xfffff000f000f000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00aa00aa00
  | 0, 15 => 0xffffffff00000000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000
  | 1, 0 => 0xfffffffff0f00000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x65573c3a4755734284
  | 4, 0, 0 => 0x806548362857f65573c3b5755c573b2857f6558361d56557342e2857f6557361f582655c312858165483627565573a341f5655548361f5
  | 5, 0, 0 => 0x6557473b34286655c553f3b1f67f65362d281f67f655c32271f67f654837282667f654836281d67f655c3b1f176007f6558361f57f65362f281f67f65573b341f67f6560583b1d67f654836281c67f654832302867f6560573b1f6817f6548362867d5c52483b286
  | 5, 0, 1 => 0x7f655848361f67f655c3f312867f654836281e6655c573b2e2867f655c32281f6656055483b1f67f6e654836286655c5548392867f654835281e67f654836271f67f6e5c583b1d6007f5c403b2857f654836281a6655c573b3a1f6007f655c3b1757b655c573b286
  | 6, 0, 0 => 0x7f6c655c483b28700655c483b280a6655c55483b280a7007f654d3b28106007f5c4833280867f745c483b21107007f654836281f67f655c573b281f7655c55483b280877f655f483b281e77f69655c483b2877f655c483b281377f655c49483b2877f655d5c483b2877f655c483b28197007f4d483b28086
  | 6, 0, 1 => 0x7f654d48473b2877f654d483f3b2877f70655c483b28700655c3b14100067f6560483b281a700655c55483b1f6007f7c5c3f3b1467f655c4e483b287005c483b1408006007f3b281009086007f655c33281067f7c5c5a3f3b2877d655c55483b2877f65483b36281f7007f5c583b1f0867f655c483b28257
  | 6, 0, 2 => 0x7f655c583f3b1f77f654d483b280877f65645c48332877f6560483b271f7007f745c3b211067f655c4847332877f655c583b1f1d77f655c483f33287007f685c3b280e6007f655c3b2c0b67f66655c483b287655c5552483b2877f65644d483b2877f655c48413b287655c48473b271f77f7c5c3f3e3b287
  | 6, 0, 3 => 0x7f655c583b1f0877f655c483b280377f655c483b2a2877f655c483328087005c3b281008006007f655c48382867f7c5c3f3b281f77f6e6560483b2877f6d655c483b2877f655c48433b2877f655c483b282477f65645c583b1f77f655c543b281f77f7c5c3f3b28267007f5c483b280667f655c58473b1f7
  | 6, 0, 4 => 0x7f655c483b282377f655c50483b2877f685c483b28217007f655c573b1f67f655c483b28167007f5c3b14100867f77655c483b2877f7a655c3e3b287007f5c3f3b280167f6e5c483f3b28772655c48473b2877f6e5c483b282177f655c483b280c77f655c483b281277f655c483b292877f6e5c483b281d7
  | 6, 0, 5 => 0x7f655c55483b1f7007f655c4831286005c55483b280867f655c483b2b2877f67655c483b2877f6a655c483b2877f656058483b1f77f655c573b271f70065483b14090067f6561483b282677f655c47453b2877f655c583b1f1a77f68645c483b2877f6560483b281e77f6b5c483f3b2877f655c483b280a7
  | 6, 0, 6 => 0x7f655c483b272677f655c48423b287007f655c48322867f655c483b281b700655c553b281067f6e655c583b1f77f65483b281a1877f655c483b262077f7c5c3f3b28207007f5c533b2810600654d483b280067f655c483b280277f655c48463b2877b655c483b282777f7c5c3f3b281477f655c48443b287
  | 6, 0, 7 => 0x7f655c583b1a6007f7c3f3b2809679655c5b483b28779655c483b282777f655c4f483b2877f655c483b282277f655c4b483b28700655c583b1f00600483b2809080067f655c56483b1e7655c5648473b2777f655e5c483b2877f5c483f3b2826700655c57473b2867f6560483b281c700655c483328006
  | 6, 0, 8 => 0x7f76655c483b287655c5548473b287655c55483f3b2877f655c583b1f1e77f6560483b281d77f785c483f3b2877f6f655c483b2877f655c513f3b287007f483b1409086007f6560583b1f67f655c4a483b2877f655c573b281e7655c57473b282777f65603b2f281f700653b2810090067f655c483228277
  | 6, 0, 9 => 0x65645c55483b287007f653b1410096
  | 7, 0, 0 => 0x7f655c483b281e700655c48473b282777f65645c483e3b2887f655c483b28100887f655c483b28141087f655c48473e3b288007f5c483b28080477f655c483f3e3b288007f72655c483b287007f65645c483b1477f655c48473b281e8007f7c65483b280970000655c55483b286007f655c483b281177f655c48473d3b2887f65645c483b28108
  | 7, 0, 1 => 0x7f745c483b28087007f5c48473b280877f655c483b281f1d8007f655c58483b1f7007f655c483b271477f655c483e3b28088000065483b28090067f655c5b483b281087f655c483b2827108007f7b655c483b287007f655c483b280b7007f655c483b14087007f655c57483b287007f655c3b28100f77f655c483b28201087f7b655c48473b288
  | 7, 0, 2 => 0x7f5c483b2814087007f74655c3b28107007f655c473b28107007f655c3f3b2810700007f65483b14096007f655c3b28211077f65645c483b281f8007f65483b2810097007f655c483b28267007f655c4c483b1477f655c57483b28278007f73655c483b2877f655c48473b281f87f655c483f3b281f87f655c483b28211f87f655c483b28271e8
  | 7, 0, 3 => 0x7f655c483b28271f8007f65625c483b287007f655c3b2810087007f655c483b280f7007f5c5b483b28087007f5c483b2827087007f655c3b281410700007f654d483b286007f5c483b28080577f73655c483b282787f655c483b281f0887f7c655c5a483b288007f5c483b2820087007f65645c3b28107007c655c483b28007007f79655c483b287
  | 7, 0, 4 => 0x7f655c483b281f1a87f74655c48473b288007f65483b281f097007f655c54483b28700007f655c583b1f67f7c655c483e3b28800007f483b2809086007f655c48453b287007f655c5b3b28107007f655c3b282710700007f655c483328600655c58483b28007007f7c655c483b147007f655c483b28047007f78655c483b287007f655c3b2820107
  | 7, 0, 5 => 0x655c483e3b280077f655c48473b282087f7c655c483b282687f655c483f3b28208007f6b655c483b147007f655c55483b2877f655c48473b281487f655c483f3b281487f655c483b2c281080000655c483b140067f68655c483b2810800007f653b2810096007f655c3b28100d700655c483b2810007007f7e655c483b287007f7c5c483f3b287
  | 7, 0, 6 => 0x5c483b2808006007f5c58483b28087007f655c483b280177f655c483b28200887f6e655c483b281f8007f7c655c3b281077f655c483e3b281087f655c483b2814088007f655c483b280577f7c79655c483b28800007f745c483b216007f655c483b141077f65645c483b282087f7c655c483b281f87f65645c483b28148007f7c5c483b28087
  | 7, 0, 7 => 0x7f655c5648473b288007f655c51483b287007f5c483b2810087007f655c3b28100e70000655c3b2810006007f655c483b281a7007f655c583b2810700007f7c5c3f3b286007f6564483b28097007f655c483b28157007f655c4c483b28700655c483b281f007007f7a655c483b287007f6548473b28097007f65483f3b28097007f65483b2821097
  | 7, 0, 8 => 0x7f65483b2827097007f71655c483b2877f655c483b281f1e8007f5c483e3b28087007f65635c483b2877f7c655c48473b2887f655c483b2827158007f655c483b1f147007f6560483b281f7007f5c483b2808077007f65483b2809087007f655c3b2c2810700007f5c483b140867f655c483b281f1087f655c59483b28108007f68655c3b28107
  | 7, 0, 9 => 0x7f68655c483b2877f655c48473b281187f7c655c5b483b2887f7c655c483b28278007f5c483b281f0877f65645c58483b2880074655c483b280077f655c5848473b288007f6e655c483b2877f655c58483f3b2887f7c655c483b282087f7c655c483b28148007f655c3b28100b7007f655c3e3b28107007f655c483b271f700007f655c3b14106
  | 7, 0, 10 => 0x655c483b2820007007f655c3b281f107007f655c48473b147007f655c593b28107007f655c483f3b147007f655c483b21147007f6b655c483b2877f655c58483b2808800007f5c3b281008600655c483b28140077f74655c483b281087f655c48473b2810800007f5c53483b2867f655c483f3b281087f655c483b2821108
  | 8, 0, 0 => 0x7f655c483b282777f655c483b282077f655c483b280877f655c483b281477f65645c483b2877f74655c483b2877f655c48473b2877f655c483f3b2877f655c483b28217007f655c3b281067f655c483b281f77f655c59483b287007f5c483b280867f655c483e3b287007f655c483b1467f655c483b28107
  | 8, 0, 1 => 0x655c483b280067f655c58483b2877f7c655c483b287007f65483b280967f655c5b483b287
  | 9, 0, 0 => 0x7f655c483b286
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f800001f800000000000000000000000000000000000000000000000000000039ff8001ff00000000000000000000000000000000000000000000000000000038780001f7000000000000000000000000000000000000000000000000000000319f80019f0000000000000000000000000000000000000000000000000000000e607fffff0000000000000000000000000000000000000000000000000000000787ffffff000000000000000000000000000000000000000000000000000000078780000800000000000000000000000000000000000000000000000000000000007fffff
  | 0, 1 => 0x38c787800000000000000000000000000000000000000000000000000000000038c0001f1e0000000000000000000000000000000000000000000000000000003807801f000800000000000000000000000000000000000000000000000000000001879b1f9f00000000000000000000000000000000000000000000000000000001879b1e08000000000000000000000000000000000000000000000000000038c6007fffff000000000000000000000000000000000000000000000000000007c07f80fe070000000000000000000000000000000000000000000000000000003fff8001ff
  | 0, 2 => 0xc709e7fbfe680000000000000000000000000000000000000000000000000000ffcfe7e4e0680000000000000000000000000000000000000000000000000000ffce607fffff0000000000000000000000000000000000000000000000000000ffce6064e0600000000000000000000000000000000000000000000000000000c7086060e1f7000000000000000000000000000000000000000000000000000038cfe79f1e68000000000000000000000000000000000000000000000000000038c787ffffff000000000000000000000000000000000000000000000000000038c7879f1e08
  | 0, 3 => 0x30180001970000000000000000000000000000000000000000000000000000003018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001860000000000000000000000000000000000000000000000000000ffcfe7ffffff0000000000000000000000000000000000000000000000000000ffcfe7fffe680000000000000000000000000000000000000000000000000000ffcfe78000000000000000000000000000000000000000000000000000000000f80f807f0068
  | 0, 4 => 0x319f80000000000000000000000000000000000000000000000000000000000030181b1f9700000000000000000000000000000000000000000000000000000030181b1e000000000000000000000000000000000000000000000000000000003018000197000000000000000000000000000000000000000000000000000000301800000000000000000000000000000000000000000000000000000000000001879b1e0800000000000000000000000000000000000000000000000000000000001b1e0000000000000000000000000000000000000000000000000000000031801b0198
  | 0, 5 => 0x6006000c1e6000000000000000000000000000000000000000000000000000006006000000000000000000000000000000000000000000000000000000000000000000001e6000000000000000000000000000000000000000000000000000038f79f9f1f9f000000000000000000000000000000000000000000000000000038f79f9f1e08000000000000000000000000000000000000000000000000000038c7879f1e08000000000000000000000000000000000000000000000000000038f7879f1f98000000000000000000000000000000000000000000000000000000319f9b1f9f
  | 0, 6 => 0x3006001c19ee00000000000000000000000000000000000000000000000000003006001c01ee00000000000000000000000000000000000000000000000000003006001c01e800000000000000000000000000000000000000000000000000003006001c01e8000000000000000000000000000000000000000000000000000006006718d9ee000000000000000000000000000000000000000000000000000006006700c1e6000000000000000000000000000000000000000000000000000006006018c1ee00000000000000000000000000000000000000000000000000000000000001e0
  | 0, 7 => 0xc7000060e0000000000000000000000000000000000000000000000000000000c038006001f00000000000000000000000000000000000000000000000000000c0380000000000000000000000000000000000000000000000000000000000003036181c01ff00000000000000000000000000000000000000000000000000003686671cd9ee000000000000000000000000000000000000000000000000000036866700000000000000000000000000000000000000000000000000000000003680671cd800000000000000000000000000000000000000000000000000000036066000c1e6
  | 0, 8 => 0xc738780000000000000000000000000000000000000000000000000000000000c7380060e0000000000000000000000000000000000000000000000000000000c7301860e1970000000000000000000000000000000000000000000000000000c7301860e0000000000000000000000000000000000000000000000000000000c730180000000000000000000000000000000000000000000000000000000000c7300060e1900000000000000000000000000000000000000000000000000000c7086060e0600000000000000000000000000000000000000000000000000000c70787e0e008
  | 0, 9 => 0xc739f80000000000000000000000000000000000000000000000000000000000c731807be1980000000000000000000000000000000000000000000000000000c039807b01f80000000000000000000000000000000000000000000000000000fffe7864e1f70000000000000000000000000000000000000000000000000000fffe7864e0600000000000000000000000000000000000000000000000000000fffe780000000000000000000000000000000000000000000000000000000000ffce6064e0600000000000000000000000000000000000000000000000000000c7387860e1f7
  | 0, 10 => 0xc739ffe0e1f70000000000000000000000000000000000000000000000000000c739ff9b1f9f0000000000000000000000000000000000000000000000000000c739ff8000000000000000000000000000000000000000000000000000000000c738787bfff70000000000000000000000000000000000000000000000000000c700007bfe000000000000000000000000000000000000000000000000000000c700000000000000000000000000000000000000000000000000000000000000c739f87be1ff0000000000000000000000000000000000000000000000000000c739f81b0198
  | 0, 11 => 0xf83f987f01f80000000000000000000000000000000000000000000000000000f8ff879f1e080000000000000000000000000000000000000000000000000000f8c787ff1e080000000000000000000000000000000000000000000000000000f83f807f01f80000000000000000000000000000000000000000000000000000f83f800000000000000000000000000000000000000000000000000000000000f838007f01f00000000000000000000000000000000000000000000000000000f800007f00000000000000000000000000000000000000000000000000000000c739fffbffff
  | 0, 12 => 0xffc7879f1e080000000000000000000000000000000000000000000000000000ffc7878000000000000000000000000000000000000000000000000000000000ffc0007ffe000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000ff3ff860e1f70000000000000000000000000000000000000000000000000000ff38787fe1f70000000000000000000000000000000000000000000000000000f83f987f1fff0000000000000000000000000000000000000000000000000000f83f987f01ff
  | 0, 13 => 0xfff1800000000000000000000000000000000000000000000000000000000000fff0187fff970000000000000000000000000000000000000000000000000000fff0180001970000000000000000000000000000000000000000000000000000fff0180000000000000000000000000000000000000000000000000000000000ffce607ffe600000000000000000000000000000000000000000000000000000ffce6064e0600000000000000000000000000000000000000000000000000000ffce600000000000000000000000000000000000000000000000000000000000ffc787fffe08
  | 0, 14 => 0xfff8006001f00000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000000ffc0607ffe000000000000000000000000000000000000000000000000000000fff19fffff9f0000000000000000000000000000000000000000000000000000fff19ffffe000000000000000000000000000000000000000000000000000000fff19f8000000000000000000000000000000000000000000000000000000000fff1807fff980000000000000000000000000000000000000000000000000000fff1801b0198
  | 0, 15 => 0xffffff8000000000000000000000000000000000000000000000000000000000ffff807ffe000000000000000000000000000000000000000000000000000000fff9fffffe000000000000000000000000000000000000000000000000000000fff8787ffff70000000000000000000000000000000000000000000000000000fff8787ffe000000000000000000000000000000000000000000000000000000fff87860e1f70000000000000000000000000000000000000000000000000000fff8780000000000000000000000000000000000000000000000000000000000fff8007ffff0
  | 1, 0 => 0xffffffe0e0000000000000000000000000000000000000000000000000000000ffffff8001970000000000000000000000000000000000000000000000000000ffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ec20001480000000000000000000000000000000000000000000000000000001eeb00014c0000000000000000000000000000000000000000000000000000001c6900014400000000000000000000000000000000000000000000000000000012ab00010c0000000000000000000000000000000000000000000000000000000c406deaf300000000000000000000000000000000000000000000000000000002826deabb000000000000000000000000000000000000000000000000000000028200000800000000000000000000000000000000000000000000000000000000006deab3
  | 0, 1 => 0x18c386921408000000000000000000000000000000000000000000000000000018c1049214000000000000000000000000000000000000000000000000000000180382120008000000000000000000000000000000000000000000000000000018c386bb7e9b000000000000000000000000000000000000000000000000000018c38692140800000000000000000000000000000000000000000000000000000000006deab3000000000000000000000000000000000000000000000000000003c03d807e070000000000000000000000000000000000000000000000000000001eeb00014c
  | 0, 2 => 0xbccfc6d694680000000000000000000000000000000000000000000000000000a40ec24480680000000000000000000000000000000000000000000000000000a40c406deaf30000000000000000000000000000000000000000000000000000a40c404480600000000000000000000000000000000000000000000000000000a40c406deaf3000000000000000000000000000000000000000000000000000018cfc6921448000000000000000000000000000000000000000000000000000018c386fffebb000000000000000000000000000000000000000000000000000018c386921408
  | 0, 3 => 0x433039296b9700000000000000000000000000000000000000000000000000004330390001040000000000000000000000000000000000000000000000000000432010296a9300000000000000000000000000000000000000000000000000000210290849860000000000000000000000000000000000000000000000000000bccfc6fffefb0000000000000000000000000000000000000000000000000000bccfc6d694680000000000000000000000000000000000000000000000000000bccfc69214480000000000000000000000000000000000000000000000000000bc0fc2568068
  | 0, 4 => 0x5bf3bf92150c00000000000000000000000000000000000000000000000000005bf13dbb7f9700000000000000000000000000000000000000000000000000005bf13dbb7f9700000000000000000000000000000000000000000000000000005bf13dbb7f9700000000000000000000000000000000000000000000000000005bf13d92150400000000000000000000000000000000000000000000000000005be396bb7e9b00000000000000000000000000000000000000000000000000005be114bb7e9300000000000000000000000000000000000000000000000000005833823b0198
  | 0, 5 => 0xa61c694cc9e60000000000000000000000000000000000000000000000000000a61c690001440000000000000000000000000000000000000000000000000000a61c694cc9e600000000000000000000000000000000000000000000000000005bf3bfbb7f9f00000000000000000000000000000000000000000000000000005bf3bf92150c00000000000000000000000000000000000000000000000000005be396bb7e9b000000000000000000000000000000000000000000000000000058f386bb159800000000000000000000000000000000000000000000000000005bf3bfbb7f9f
  | 0, 6 => 0xb69eef5cd9ee0000000000000000000000000000000000000000000000000000b61eeb5cc9ee0000000000000000000000000000000000000000000000000000b61eeb5c81ec0000000000000000000000000000000000000000000000000000b41ec25c81e80000000000000000000000000000000000000000000000000000b69eef5cd9ee0000000000000000000000000000000000000000000000000000b69eef5cd9ee0000000000000000000000000000000000000000000000000000b61eeb5cc9ee0000000000000000000000000000000000000000000000000000b41ec25c81e8
  | 0, 7 => 0xe720106deab30000000000000000000000000000000000000000000000000000e43c406d81f00000000000000000000000000000000000000000000000000000e43c400001400000000000000000000000000000000000000000000000000000f73efb7debff0000000000000000000000000000000000000000000000000000b69eef5cd9ee0000000000000000000000000000000000000000000000000000b69eef10114c0000000000000000000000000000000000000000000000000000b69eef5cd9ee0000000000000000000000000000000000000000000000000000b61eeb5cc9ee
  | 0, 8 => 0xe73c790001440000000000000000000000000000000000000000000000000000e73c506debf30000000000000000000000000000000000000000000000000000e730396debb70000000000000000000000000000000000000000000000000000e730396debb70000000000000000000000000000000000000000000000000000e730390001040000000000000000000000000000000000000000000000000000e730106debb30000000000000000000000000000000000000000000000000000e72c506deaf30000000000000000000000000000000000000000000000000000e722926deabb
  | 0, 9 => 0xff3ffb12014c0000000000000000000000000000000000000000000000000000ff33927febbb0000000000000000000000000000000000000000000000000000fc3fc27f81f80000000000000000000000000000000000000000000000000000e73c796debf70000000000000000000000000000000000000000000000000000e73c794481640000000000000000000000000000000000000000000000000000e73c790001440000000000000000000000000000000000000000000000000000e72c506deaf30000000000000000000000000000000000000000000000000000e73c796debf7
  | 0, 10 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffbb7fdf0000000000000000000000000000000000000000000000000000ffffff92154c0000000000000000000000000000000000000000000000000000fffd7dfffff70000000000000000000000000000000000000000000000000000ffe114fffeb30000000000000000000000000000000000000000000000000000ffe1149214000000000000000000000000000000000000000000000000000000ff3ffb7febff0000000000000000000000000000000000000000000000000000ff3ffb3b01dc
  | 0, 11 => 0xff3ffb7f81fc0000000000000000000000000000000000000000000000000000fcffc69215480000000000000000000000000000000000000000000000000000fce386ff94b80000000000000000000000000000000000000000000000000000fc3fc27f81f80000000000000000000000000000000000000000000000000000fc3fc21201480000000000000000000000000000000000000000000000000000fc3d407f81f00000000000000000000000000000000000000000000000000000fc21007f80b00000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 12 => 0xffe3969214080000000000000000000000000000000000000000000000000000ffe3969214080000000000000000000000000000000000000000000000000000ffe114fffeb30000000000000000000000000000000000000000000000000000ffe1149214000000000000000000000000000000000000000000000000000000ff3ffb7febff0000000000000000000000000000000000000000000000000000ff3d797febf70000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ff3ffb7febff
  | 0, 13 => 0xfff3969215080000000000000000000000000000000000000000000000000000fff13dffffb70000000000000000000000000000000000000000000000000000fff13dbb7f970000000000000000000000000000000000000000000000000000fff13d9215040000000000000000000000000000000000000000000000000000ffed54fffef30000000000000000000000000000000000000000000000000000ffed54d694600000000000000000000000000000000000000000000000000000ffed549214400000000000000000000000000000000000000000000000000000ffe396fffebb
  | 0, 14 => 0xfffd54ff95f00000000000000000000000000000000000000000000000000000fffd549215400000000000000000000000000000000000000000000000000000fffd7dfffff70000000000000000000000000000000000000000000000000000fff3bfffffbf0000000000000000000000000000000000000000000000000000fff3bfffffbf0000000000000000000000000000000000000000000000000000fff3bf92150c0000000000000000000000000000000000000000000000000000fff396ffffbb0000000000000000000000000000000000000000000000000000fff396bb1598
  | 0, 15 => 0xffffff92154c0000000000000000000000000000000000000000000000000000ffffd6fffffb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffd7dfffff70000000000000000000000000000000000000000000000000000fffd7dfffff70000000000000000000000000000000000000000000000000000fffd7dfffff70000000000000000000000000000000000000000000000000000fffd7d9215440000000000000000000000000000000000000000000000000000fffd54fffff3
  | 1, 0 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffbb7fdf0000000000000000000000000000000000000000000000000000ffffffbb7fdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 131 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 131 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 131 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 131 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 129
  | 6 => 919
  | 7 => 876
  | 8 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd477b077c48fba6bbc3047b3b196a76ba3feafaf91d84aca7b77eb875d1fc7ae4754394f43624fc22ca2001912542352
  | 5, 0 => 0x848761d0847f802284734a8680708ce77fd25f3c7bad22b37b093fc078f952ec77d4004477b9e8d1752f6caa7406e4b9715d538b6c4d86066c2765076ba4c9036afedded6ac3a26467e8615762209adb610b28bb60e507b85f0349685ed8eb7d5aaa7a7359a1a6a9573961a953ada11f537330ff519f532950276ad84fb3e3134f01963e4e81090f4de480e14add608c4a283a1a48661534483525ff44b57903426cad83414ccc1a3ec12b393961e22237704a5035c463aa301735042cb28d372c67c1cc2a0f5ab32928b06b25165b9e245983cd158d4096137aae3412e0df5e0f95705d0e6f86ef0e5f87100e4fe7ed0c839d240bcccd3e03c96e41038efe53
  | 5, 1 => 0xfa9aff40f8f55e0bf0d006c6ee044e2febe08bd7ea067a70e7c28134e3e6fef2e2fb73e8e2dba7dadf028785de2a32c4dcb66616dc598e9ddc168169da595711da264499d53e7f81d4cc6f2cd279338fd1c68c0acf172256cdf68a72cde7fb6fcd033d68cbe2d917ca5eaaddc86446bec7901b05c7191418c637ed79c46fe1c9c2db46f7c087f056be5e95b8ba656a20b9594957b5d8b7fdb5b5ad20b10f9881b10e1e86acc547dda95f9888a0d0dee29939b7849870a5ec98578d629676513994ac0a329406aa8793aa945e9223d26890a5e53290549f958ff9ae3b8ff8f5148f484b6a8e62221b8b8b8019898a14e9883d6463878d0cab86875fcc8499e394
  | 5, 2 => 0xfde1fa5e
  | 6, 0 => 0x1213242810d0a78210ce97cb10aad9391095dc220fe9087a0fc44b990f58d2600e97d7a00e6a84970e672de40e2e664c0e188a6c0e068d260dcf1b7e0d8906ba0d40d3a10d3c8c2a0d3794ef0c7a47c70c02b00c0bba4b3c0babb12a0b7cc4310b7b395d0b4e11f70afd23730a7e1c060a59d73b09f865c109bfbb7709a2e59209284d6508411f47083e7b2b079952df0723f53c07211e7407173053067bde44066d256a0637073a0633a438060230460589d7660577e39f0515842b04f9b26b048cb87c04897b4b042a015c038efe5303363e6e02aae57c0294f9e2024b45d902290e2b0213bf1701a96151012b3d5d0120aaf4011210e200990eb100946c0f
  | 6, 1 => 0x22fa59b122eb1e15229c66b721aed49f21adc7e42187826920fca08b209c791f1feb1dbe1f9728f91f50f3591f4a95ef1f3cc4dc1f26d4bb1ed6d1901ea1d9311e7347261e4a10381e388f211de33ef01d3def6f1ca6fe111c932d751c909b6c1c4a1e931c33810f1c2a38d81b7a127a1b3e5a041ad06dd91a5debe119cb944719c8d9d9197d8f34186191d8185feddd18266d3618241a6717ffa304173fba70172ad373170b347116face9f169027c2160c17bf15c1357f14fe270114f5849414d4edfd14d3876a14d2a156148f7120148f346b148c1acf1473e03614460aba1424812413b06ff012f0fa4412f0a69512ea99c812d2047e12a44f271292b1b8
  | 6, 2 => 0x39e13adc39d5a0b93910224e38ff58ef37a680b337920c31375386733737613237140a3d36c2dff336a5e53a366b628635c869ab35999a7735610f9634c3a2cd34854920346bbcab340077aa32bb3b4832a17e34328f3c54328a66f731e2089631caea44319bba79318ddf403162cfcb30b555c42fc764c82fc73c722f1d30932ea475b02e57770e2cf3a4a12ce59c862cba3a512c41e45e2b9f10672b3dcfce2b0f092e2abb79392a67b1b62a41a3042a2a02852a1c22472a109dce29d6620429b519ea295433ca293786e6282724ac2807ddec27b339a826b5fac4266e5c27266515e92555335b25224d0f24fe5170248f29382454cfae2445dcd323ed8dfb
  | 6, 3 => 0x487c29a0486c6370484ad95d482d48af47f40a9047e9dfe147aeb389478030514758a48a4701c36b46dc514946a9e9e846898b04466eae6b4621284445ff43a545cbc07545bf7209459e46be44f2f97944e58fcd44c7fcfb44b57903430f57a742a1faa7429e25d6427aa968427a2117426448ef421de9e442101f9941f4541f41c7285340df133e4089bac0407ce35c403998863fd246a93fc655c93fa3c5443f995f483f839cca3eeb98f53ee2eb243edc09503dd22d643dca08423db139153d8e07633d8210ce3d5ef91e3d594aea3d0867ac3cebac7e3cce1a5e3c823dcc3ba5b6603b9030273b6a29dc3b04a6763ab829083a823f693a6a22dd3a60dcba
  | 6, 4 => 0x5c3a352e5bf5895d5bc2b23e5b7f13b15b0a32615b04b2ac5aa4204f59e806ed59a0f0ce599cab90591ea3e958bf12035898ec7358764ae957e4168257cd13845761b64056dfee6f56b03de456ac55f8564123a65618a14f55b9bb615571797055298c19550d0ea854c9931754a6d0d5545cf90b542d7440541a582153ef7cea537340195306a4fc52fce9c15221318b5200100f51eb6f8950d19bae50bbd8df4f1939f44ef2781a4ed27c114ea5d6e74e81090f4ddebc224dd286d34da1b2f34d0813454cf35f404cee0b684cedb7634cde18404c27f6b94bd21ca64b61b7a14af537884ae1dbfb4ad13e4349bcc5d3496f7c3a48eea38448a16840487c36e5
  | 6, 5 => 0x70b688837024aebc7014659e7005142e6fccc7aa6f92b3476f093a386f0257c86eb2e6e16e9e29bf6e7937e66e5fd4a26dd317086d81b0696ce186546c75930c6c483fab6c44f2976c3a95386b87ad896b1ea78d6adf53af6a1634c669938d6e695f938d693b664368be637c689f3508688dc0e96871ad63684bf863682ffa2b67eec82f67926eb7672e965167228a66670588bf65e77ed065d9d425655c7e1064beaa3b649b876a641946996407ac1d63aa120163869f98633894a6629132d461dc39cb61af174861ae9f6361586fa46045b36760186419601606915f6bc9d65f2a3a605eda029b5ea1ea955e527aa65e4cddd85dfe41b45dbcd03b5c8f5833
  | 6, 6 => 0x7ed589017ebf9b547eb74ee57e843f377da2696f7d8e6f007d26746a7d1da2657cf786e27ceeeb457bf2637e7be7cb8d7abfde557a92b67d7a724ae57a702c817a6ded297a6994e07a0fbd0379be5b4d79bdb99d79b18ca879a9dc1e799678e978b23a84788102297812d0d77800059d77ac8b3577a3c363776959547758fe2e774f98c47702f61d76d4358076ae0af77666ae3b763ff147763d3c98760176cb75d5b3cd75d236f675c7373675779b0f75026b3474db85067478d047742d2db67428333473ff542d73a374de736d93377337d4f87305cb4572f4ceb872cc9c1572c35f0e728120ac72383f2171bcc8c7716122797119a4427110a75c70ce1154
  | 6, 7 => 0x8e4a86938e15c9498de4c4178dc9c6878db9dd428d9bfe0e8d703c0a8cdc52e08cb2aeb98ba5f5aa8b98cfae8b8c57488b66dad88ad3876b8ab6fb6f8a9d5fa78a8460b48a83eb608a2f646189fa5ac689e86a008993c37c897940698978f91b88c4382088b6393a885dcc40885ae94d8859dfc48841b047880365f98748514a872a7b4686d40b4086adce2786667b7d85798ad18552e7768509ccc9848761d0845c0ec883c8687e837198e1833a1ab282d08e5a82a5dfb482a3733c82867f49827f423e82468481823f8b5981fa9f38819c96658197527380d6dce080bdebac80943235804b5b0d803e9b18800d4a687feac06c7fb5ad897fb49f257f753633
  | 6, 8 => 0x9ff6bb849fc4b9c39f4273b59f12d99b9ee187a69eba3fbe9e96036e9e5182789e3652ec9e3445d29dfdab7d9de637509dc02b079d0e53799cf868859cf5931e9be67b6f9b2660709b22fdf39aeae4bb9a94ac4f9a5736399a4ab71c9a43d1bc9a0ccead9a09c9ff99f9c02699ec2a6899aad29f9947fc5b9882d479986e8c709859f90298381ded9815a7eb97ee841a97ed620097e6c9ad97dd0f6b96fae13896326ff69612d0f495d214359596b39a951d8ba8945e160a941c6eb293c2818f93b7e230939150eb93733c12933ce419932d956c928556c591c90aff90a5e5329090517a90318f5a901ebc418fde12ea8fbff6a28f89768b8f74eeb18f57ea8d
  | 6, 9 => 0xb33c9ab7b2f899d5b28ce851b284dbcfb2739b1cb2554056b22a9668b21f39f6b1a5d793b18730beb0fd1683b0928743b07bcef3b07116a9b020b65eaffe2c62af8d9226af63c7ffaf4112bcae50c1b8ae0125e1ad7db070ad567baead3e2279ad2ced1aacc1c3d7aca43c61ac8159e6ab30f64baab406f9aa3cd25ba9f7a9c2a9d5e632a9a4e350a951d2b7a93d8756a92fa3b6a916db88a8cffa92a84b926ca8042d00a7cbef60a748fef1a72cb49da6c7e2a2a652eb5ea63fc208a627415ba4883c4ea485cab0a459c26ea423417da41d414da3bf2472a2e4af63a2d718a6a29880bba1df8aeea18fca3fa1844060a137fab3a099b140a08ec4baa01b96d5
  | 6, 10 => 0xc2d88709c29ed82dc26a4591c22ea967c216333fc201e3a6c1d40692c17a4b58c1480280c0c241f6c0a4befbc00fd27fbffc3c0dbfdb4ea1bfa59065bf885aa7bf769da7bf1f3872bf1ac3b0bf0b74f5bee0ea5fbed73f94beca90e1be0404e6bda04867bcfce9a7bcaf55e7bcabd9d4bc620b21bc5484e2bc2ec1d5bbdcebdcbbc8d566ba97ccaab9b0f528b9a4f19db989dbecb982ef1db954ade9b9311b50b92c4b58b8914bf8b86c5e2db8581b26b848dfeeb845066cb7e5e537b73a4a67b6dd739db6a981b4b61e3edcb5de6e4eb5d2b4cbb5d15e6bb5945712b584d782b5623005b516c96fb4d9d56cb49b70a1b3f22f59b399e1b1b395f70bb3731549
  | 6, 11 => 0xd4e7e067d4b4d01ed468fa66d3e8f29dd39e6e6fd2987823d2488095d2083d7fd1eca24cd0a7ffa6d0a1a2afd08f1172cffbd785cfa178cbcf112672ced5c76fcec8dc12ce67c19fce0076c2cdba3d3dcd212e99cd1fcc1ecce639c2cc648df0cc25c607cbdba101cbcaaa66cb58598ecb1ed390cb1723a9cabe899dcabd03f3ca7747d7ca6e0d15ca2731f6c9b9796bc975622ec9633337c9433cdac93e3e6ac93bb84bc8f4ea6ec898e591c88079bcc866bb71c7de860fc7c45ed4c7be8d4bc736d64ac6f7a722c6d81a59c6cad37bc6b55ef7c66c9260c6539ec4c5870fd2c54a888cc537ce5cc5275a54c4d3b2a6c4c7e5ffc477d596c45ec7c8c31a612c
  | 6, 12 => 0xe76980c0e6effddae6c76fafe69bd484e61a0b5ce5f8abc9e5f5f969e593eae7e55b830de5414bd0e5303fe4e4eb37dee4bf3560e4779db3e353bd96e3436495e33e239be2f852c4e2d09bafe2bd26dde26462c9e260eeaee2443cfbe1e7d204e13ba8c8e1247ab2e0e42f2ee0b9eb72e07e17dee0792cc0df58f92ddf44a175df3c156edf34a9aedeb533b8de843cd5ddf5206bdd10e17adcfbbd24dc790bdbdc565d92dc37a607dc1314ffdc02343cdb12d0a4db0ff704da6f9f0ada25ee83d9a1bc3cd8cbfaaed897a0c8d7b1dc53d782ffadd776cc1ad76e05dcd6cc3ccbd6b7980cd6b5f3fdd6a763f8d655fb27d600f02dd5766b70d56cbac8d548ef96
  | 6, 13 => 0xf9e73460f9b2c5b8f9a79139f9804016f976eeacf9401a98f9203c92f8fff6b2f8f55e0bf8b2366cf88e24edf8272fd1f801529df7e0903ff78c14ecf7889eacf754edbbf6a15fb1f5cb738bf5c2d45cf587b71af5478dcaf4ff1e08f4db4b05f4d76a69f40c4197f3e3326ef321f2a6f31ee0ecf31780b1f2b48e2bf1a6bb0bf10ffb45f0c92c5cf0b3aba4f091d6bdf057a179f052c448effda694efb3cf1defab4a5eef79f2daef77d56cef3784e0eeaaba4eee4f9bdeedfec914ed6b6e32ec9de319ec6e01d8ebbff3aaebbd94ffeb9ead5beb84affeeb527b69eaaded82e9e588e1e9632fcde95f4a3ae9438d34e9362695e8d39ca4e81ac67ae7e176e8
  | 6, 14 => 0xfffa15c5fff59577febb697afe26216ffe0a5b83fdd27b08fd84bbe5fd66f22ffd535ae1fcf7db58fcf255b1fcca8af1fcb4d0c6fc3abfa0fc0463edfbbee113fba913a3fafb9226fafa357efaf4bc70faee4963fa8bd2fafa757e9d
  | 7, 0 => 0xf5cf7e40f43a8490f10e98c0edc97e70ed4824f0eb8f7db0e2c54530e1ee31d0e188a6c0d98a4cd0d6fa0100d669ace0d3794ef0c637f470bdd9f050bc87bac0bb9bece0b9b7f580b2473cc0b1e4a020ac046cb0a665c430a416c960a2d90e70a1e2cee0a1a4a850a0f8f7e09fa8d4609cc6012098e92f2095a3b7a093c2cf908e362ea08de261908cdcc13087f8c5007fbb50d07d38d6a07ce7e9c06ef944406b21f660692c911067a37ec0660727f063caaaf061c84e1060230460586a8480567a7f205593cca05346f7705232841050e422c044f80c4040ec6f10407df5b0363f36e02ef8e2e0271e61e0271350b02673a62016586ec00bceba4004efccc
  | 7, 1 => 0x23e932a52357985422c108c4224bb1bf21ad4996215c4a3020dfeed81ff1ec0b1f56205c1f47864a1f0767e41ebdca3f1e9d06581e413c0e1e21a78c1da0ab001d8f159a1d500bc71cf03e271cd11dd41cc422851c8a52421c5323091c43eafe1c20ff111be096aa1b7e31791b772d421af07e731aea370d1ad06dd91a531a231a37ba581a20e06e19a3bb711941e4621932bb2318ceef6018be6d601835c39917d20fab17c69f2216f728d216b4ed1a1615ef2514a66ac8139977081343864e13412e1812c289c21287aae212121ce9117b8a19112edf9c111613431103c3881102756c10b8a594109dd4f40ffd76370fe0a3180fd6a3110fc555090fa62162
  | 7, 2 => 0x3719e04d366698cb35f4697e35bf61a4359110c1357013cc3518277c34d038f334c3d69634672568343232003430bb26338dcfe032bc5e113253541c323403dd320d55b93201dea031e5e55831ba92c9318739fd30d9c48f30d1010a2fc4e0412f89d0802f15b24f2e7bdfc22e3b4be22dfae3362df9c1012d99525e2d4a765d2c8b8f242c3acee02be62a842b7939a12ae140662a2718ca29dc4131298de0a429866c922911c7d528d39c5128cd40e928cc99b428b8d67128b4dd7828a1b085289960b5282bd25927a6ecba27986fe7277532de26826e2d267d28c52637d616258c9021256e38e22515db9624d7ed3224951643246c7ca22438b78e24381114
  | 7, 3 => 0x4ee751144e7b838e4e77cd844e5c65d64e05b2824dfcb1da4de2f7cb4d8c0c9c4d635d994d4c84f24ce260134b42fd3e4b362b194abe0b5049d91c4648ea9e6f48e0e4d748d1d956485f77ed4859367e482d1794481178b147c3e898472323e746af9e47465f604c463d5354461999da45860fca457cc48745087d9544e31918444f1bf143d6f84f43bb7d1043ace2fe42ad8c52429ef240424ea29841f071514145d82441297f39401b8e7b400bc8f53f30bd143dc45fb13da121bf3d51779e3cd40ead3cb168ab3cad594f3c3835c33bfc96363beff3d23ba55f4d3b178d4f3aa93ea03a4fd1583a04f7da39f9e3db3939516338f8d7113769b0623736d4c0
  | 7, 4 => 0x6474461564194699637b70f363649e986352bd8e62f0818b62c0931262820c6461d87e17618a3e54616660b36107398260f2eb926056b936604979c16030022e5f6642735f3b50fe5e6cf9d55dc9d2ff5dc134c45d1751f75c385fc15be6ae7d5b93f57b5b8dd85a5b0cdbce5abfcc7a5a5c6ef55a46506059561e69594cc778593a1bde58648bb6579cbe0c56fb9fba566baaef5662aedd564b420c56489fe3564123a655d29f34553d514e5511278954c67e6b54af9f9e54a6d0d554313085539553cf52f57879525f1db5522fbef4522f88335200100f51d8afd151512cf750d1293850b7d375509fd80650891647504fc80850389f3b4f8262764f6a5516
  | 7, 5 => 0x74d5e13074360589736ed68c732b927272edda0072cd198d72620e8e723d6d2771ac0f2171646db87158a55b71541dd0712dc5aa712618d470c2263d6ffc6cb86ff790ff6fbf84ea6faa648c6f79978a6ecfcd096ebb719e6eb2e6e16e9e29bf6e9a38aa6e66172d6de5e8a46db8e2706d5285a26d3513dd6d21942d6cf328eb6cc4d4a16c99e3846c894d486c630c576c2b902b6bb83a6d6bb6e3e36b49391d6ac83c916a40b36c6a3991a06a2566fb69b8951469aabb0b6994bf4a697a08f06908283b69073d0368c561396848aeb76719648e670eb95d66766dbc664e5b8e65f9c55865aa961965a8362265a5af7a6524b2ee651b375e64b6b52a64b31b78
  | 7, 6 => 0x840fc85883ee4e7783d857a483a7d0a68397600e83819a76834bb11a834a0ed38331cace82e6f335829892a8824f49e6824ebc0181d74bb88143291d8139d7b380ac4f12809db500804c0b31804b5b0d802e92db801cb8748001a0f37fe414cb7f71c70f7f6c4b9b7f3e41d77f3e1a737f35d88c7eedb8507ec1fb5e7e7b28cf7e6b3e307e5ca41e7e41c85a7e39857d7e1a513b7d9f78927d9954af7d4369927ce8e7d67c9187d47c1af3947bd940597bcfe5477ba7c05c7b7c83bd7a8885ca7a7d25ea79d75c0a79bc701079a107ea79476773792352a8784803b778375c8a779a705d7701fddb7701383776a0acbf76a05fa975a06dfe7587100d7526913b
  | 7, 7 => 0x983b6f18982ca28f982093549790bd9b97625a1197101cde96a6b7e2964423c195be020f95b80b53954befc195386b8594cf619094b011519472b200933c140e92f4144192bb1782924bfdcb922ff345920aaaa991bd0fc091aef6b99141dc25912a44209128464e90fe89e090fb032c901ebc418feee2638f4fefb78ecef32b8e4a86938e1e86528d7712508d2abded8d283e7a8d0eded58cb2aeb98c6721068c1ccd2f8b5b003d8b0c90a48ae2be008ad42a6c8a7babdb8a700aa08a6dce8389a68751898a5c4388c4a2be88ae980387c902d68791e90a87770d46868f275285c2ab58857c34de850e8545848761d08450bdc0844e635e84431b8084185c9a
  | 7, 8 => 0xa9cdad5da9b5a6a3a978ec87a934aa17a8b960c8a8af6bc4a8a0eef1a897f88da8843d3ea8572b8aa7cb0773a7b239a0a793820aa77495c1a76dc09ea75f268ca73ecbcea6eda9cfa6b418b5a6619fd5a65305c3a63f4856a5a627f7a5646b9ba4dbc2c7a44daf42a449717fa43fa71aa3cfa1fea384bc71a3819c47a33b80c1a30cb4f8a2e08583a2b8dbd6a29a3558a29234b8a1d294c5a0c4b46ba0be8f02a0bbfc0fa0523ffe9fcd4b959f1649f09ebc01839e645f999e2035d49d0b51869cc6a21f9c9cb93e9b8ec8809a4fe3a89a3048189a06f1369a041e5399f457e899e5bdd6998396ea997a717a993e42a39924274f98dd0f6898b654d19855338e
  | 7, 9 => 0xbd3cdd33bd23f89dbccb78d6bcbbe0a7bc0b73cebbc52e9abbb19a9dbafbcc51bab41fd9ba904a94ba0f4e08b9d15bd5b9a4f19db99dc839b95ee12fb93330c3b90a92d3b8f164d1b8d80eb4b88fd77bb84f39b2b7f4b698b7ca1df6b6ce949bb69b6f5eb647149ab6116143b5dc2c18b5d8b7fdb58fa0d4b530ae43b521a24fb505407ab481b016b45be8cab35c4334b1ed5798b1e3cab4b1d386d5b15e1fdcb125a4c8b11d6994b1137aeab0fd1683b0a9daadb0928743b00b9d6eafcc95e5afbcb8ccaf52e090aed56754aed1e404ae21772badc77696ad73df7cad326fbbad11cfaeac841ce4ac2e5f8aaba2d5a9ab77fc1bab206eccaad9ce26aa59416a
  | 7, 10 => 0xd2b8208fd2aed411d22e04acd22dd785d1d68e62d17d6aacd16e89c3d10fc3f9d0cb4b72d077182fd06dc32fd04df7bcd03f1feccfd5b4cacf6af766cf69d7e4cf2be8cacec1f724ce994821ce54f396ce33a1cacdba3d3dcd25b10ccd1ebd7ccce73994cc10ccbecb58598eca2731f6ca1b8fefc99a9363c8ea268ac8e180c0c8a29792c89ae966c7da7f0dc7b0175bc6f7a722c6f09aa8c6a06fdec679fb82c66dfb38c62314e4c5ede1a4c5b441fdc5275a54c446d9ffc431113dc3848d20c2fdaf79c26bd41dc20c8db8c1f06f2ec1847e9ec179f88fc177a1cac15360bbc110e947c0db8ae0c0c241f6c0152eb7bfa59065befc794dbe209082bde75333
  | 7, 11 => 0xe4c2ccb5e46d1da2e3fe4ebfe3a4eab7e393a468e3749adbe36398c5e32ee795e2fd8bb2e2f22df6e2d09bafe26dba08e22e905ce1b94a07e163d9d5e151bc20e13a4381e130d58ae0b946f5e081bf4ae07f3ad8e0459b57e022e4cce008da1cdfd15785dfaa7edcdf58f92ddf505af9def9329fdea1921bde9fee20de4d3c7fdd9046a3dd1c64bfdd04933edccff7afdcb4afa0db69167bdb260922da812f79da6d9fe1d9faf0c5d9a3081bd98d8b40d930fa87d92951d9d90c8eb4d85c21dbd7a29eafd74c7a5ed684e609d652b44cd614521cd5e58a26d5c1645cd598d2a3d5649bfad544c38ed5083153d4da974bd49dd2d9d3d8536ad3663dffd3301cdc
  | 7, 12 => 0xf4977751f44d8959f40c4197f4030415f387cfd4f326dd97f2f8c229f2d59416f2c143daf2ba6d60f28072d6f2400985f1ff764af18b0dc0f14f0971f12b4558f1106b78f0dd017bf0c92c5cf03f61f4f0136596efd0e0b2ef03eb59eef5327feedbd164ee899a62ee577eb5ee0d08d3edfec914edbf37d0edaa67d7eda2628eed0ee7d6ecb3cdbdebf6dce7ebd95b27ebc63956ebb6cdf5eb453ccaead0777eeab0623fea94cff1ea6bc018ea4c8e29e9852874e91f318ce91e4bdfe90f0677e903a718e8abdfe3e89e3500e8347c49e82e778be7edc827e7844616e6e080a1e6de20aae6c58b8fe668c393e62d31f8e62c31cce57cc51fe50a9984e4ce862b
  | 7, 13 => 0xfff7e5e6ffe9b32eff76648aff42dc03ff2613d1ff067dfafe4be89cfde680f6fd82ce45fd50de1cfd1e5303fcecf38dfcbd14c0fb1abecdfafb9226fafa357efad14102fa824c57fa37a9a4f9f576ecf974a6e0f970459df91ec950f919605bf917e807f8d7fd99f8a17182f86424d4f855bcbbf84ddd3df7d69747f7c7fd35f7952602f76f119df68e9a3bf60d9daff5c8e0b6f5a92a1cf56bf011f56404b5f55d30d6f547e42af5449970f4ff1e08
  | 8, 0 => 0xfe86d27df7cc98fdf5259133ed40a328ebd7b72ce593eae7deb533b8d621ef96c9433cdac696aa3bbb594037b5bc064a9b564f5e8ca414a78a20b0e2848761d071ac0f21679438012a2807331f49e5f51615ef250294f9e201cf405d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5008520500000500852050000050085205000005008520500000524402000000050085205000000004010700000524402000000020480201000005244020000000501092020000052041202
  | 5, 0 => 0x20480201000005204120000000320c920200000510812010000053081201000000004110800000524c0201000000000000300000000000020000000085105000000000000a0000000000005000005440220100000320c9202000000000000a000000000000a00000524c02010000000000001000005244020000000320c920200000204802020000000000006000000000000a0000000000001000000000000200000000000070000000081101000000000000a00000000000040000000000002000000000000a0000054041200
  | 5, 1 => 0x8110100000320c9202000000000000200000530812010000053480201000000000000a000005110920200000000000050000020480201000000000000700000000000070000020480201000000000000a000000000000100000000851050000052500201000000000000a0000010440200000002048020200000000851050000052440200000000004110000000000000080000051081201000000000000700000000841040000052500202000005244020000000000000090000000000001000000000000a
  | 5, 2 => 0x2000002048020100000500852050000000000006000000000000600000544c4200000000000000a00000310c520000000000401070000000084104000000000000100000000811010000020480201000000000000a00000000841040000000000006000005440220100000000851050000054402201000005244020000000000000040000051081201000000000000a00000304c02000000020480201000000000000a000000000000a0000000000002000000000000a000000000000500000000000010000000000002
  | 5, 3 => 0xa00000530412000000010440200000000000000a0000020480201000000000000a00000000841040000000000005000005108120100000524c020100000000000070000052500202000000008010400000204802010000053480201000002048020100000534802010000054402201000000000000a00000530812010000000000006000000008110100000000811010000020480202000000000000400000000000010000000000002000005108120200000524402000000000085105000000000000a0000000000009
  | 5, 4 => 0x52440200
  | 6, 0 => 0x54041200000000000000500000001091010000000000006000000000210100000540c1200000000010010300000304c020000000000000050000000000005000000080620000000000061000000000000005000005010d2000000000000009000005440220100000000000030000000000003000000010c1020000054041200000000000000000000104402000000000085100000000000000300000540c12000000000000001000000000a10100000000000050000000000005000005304120000000000000010000000000000
  | 6, 1 => 0x515002000000000000005000000010d1010000000002101000000000000200000530412000000054081201000000000000300000000801010000000080101000000000000100000514c0200000005408420000000304c0202000000000000a000001044020000000304c0200000000000000a000005200e200000000008010100000104402000000000000005000005404120000000000021000000000000009000000000000200000510c1200000000000000a000000000a10100000304c020000000000c81010000000000007
  | 6, 2 => 0x310c5200000000000000300000310c5200000004210920100000534022000000000000003000005000620000000540412000000000084100000005150020000000000061000000000000002000000000000500000000c0101000000000000700000000021010000000108102000000000e1020000000040100000000000000200000000000040000053508200000004110020000000310c520000000000c8102000000000000600000320c92020000054040200000000000000500000000c810100000000000050000000000005
  | 6, 3 => 0x300000001001020000000000007000000000610000000310c520000000304c02020000000081101000000000000400000000000000000053504200000002048020100000008122000000000000006000000000000100000000411000000000000006000000000000a0000000000007000000000000900000000000070000000000005000005141220000000000000000000000000003000000010c102000000000000a00000304c020000000535082000000000109101000005308420000000000811010000000000000
  | 6, 4 => 0x210100000310c5200000000000e1020000000000009000000000000400000104402000000000000000000000000000400000310c520000000304c020000000001091010000000000004000005304120000000000c110200000000000050000000000009000000000000a00000000c9102000000000000000000540412000000000000007000000000e10200000500c52000000000000000000005000e200000000000000900000000000010000000109101000000010910100000320c9202000000000000400000500c5200
  | 6, 5 => 0x5108120200000000000000000000000002000000000000500000310c5200000000000e101000000000a1010000000080101000000000e100000000000000400000000000010000000000000000000008010200000304c02000000000000005000005404120000000500c5200000000000e101000000000a101000000001210100000000000070000000000005000000000000a0000000000005000000180e20000000000000050000052041200000000584020000000535002000000000000008000005304120000000320c9202
  | 6, 6 => 0x100000500c920000000405002010000051081201000000000000500000524c0201000000000000300000304c020000000000000070000000000000000000000000100000540412000000000000003000000000000700000001081020000054081201000005100e20000000540c5200000000000000400000000000000000000000009000005210d200000000000210100000515002000000053081201000000004010000000000000040000053041200000000000000100000000c810000000000000070000054041200
  | 6, 7 => 0xc810100000000061000000000081101000000000000600000000000050000000000006000000000000700000058c520000000000000030000000000005000000000000200000000000090000000000002000005150c2000000000000002000000000000500000000000020000000000004000005404120000000000000030000000000004000000000000200000000000030000000000003000005308120200000320c9202000000000000500000540c52000000000000005000000000000100000000411000000000000004
  | 6, 8 => 0x590020000000000000030000000000005000000000000500000530412000000054006200000005140220000000000000050000020480202000005150c200000000000000500000000000050000052041200000000000000a000000000000a0000010440200000005408120200000540062000000000081101000005110d200000000000000a000005108120100000310c520000000000801010000010440200000000480e20000000000000020000053440200000005348420000000000c910200000510122000000010440200
  | 6, 9 => 0x181220000000000000010000000000004000000584020000000000000020000000000000000000000a1020000000000007000000000000500000000c910200000000000030000000000005000000480a2000000000000005000005000e20000000000000020000050105200000000000000a00000310c52000000000000005000005140e200000000000a1010000000109101000000000000100000540412000000020480201000000010810300000058c0200000000000000a00000000000070000052041200000000000000a
  | 6, 10 => 0xc810200000535002000000000000005000000000000600000304c02020000000000005000000000000700000510c1200000000000000400000000811010000000000005000000000000a000000080e20000000000000000000000000004000000000000200000000000060000000000005000005304120000000421092010000054081201000000000000300000310c520000000000000010000000000001000000000000900000000000060000000000005000005148020000000000000000000054081202000000000000a
  | 6, 11 => 0x30000040500201000000010c10200000104402000000000000007000000480a20000000000000040000000000006000000000000500000530402000000051508200000000000000300000000851050000010440200000000008010100000540c920000000540412000000000000005000005308120200000000000040000000000000000000008110100000000000000000053041200000000000000400000304c02000000005904200000000010810200000514c0200000000000000500000000000030000000000005
  | 6, 12 => 0xc4100000005308120200000540812020000000000003000000000000700000000c01000000053041200000000000000000000000000030000051081201000000000000a00000000000090000000806200000000000000500000304c020000000540412000000000101101000000000000300000000811010000051508200000000000000900000304c02000000053041200000005348020000000000000090000000000003000000010810200000000c9102000000080a200000000000000400000000000010000000000005
  | 6, 13 => 0xa101000000000000200000204802010000000000001000000000000200000540412000000000000004000004050020100000000000020000000000003000005000620000000000000070000000000004000000000a1020000000000009000000000000a0000000000005000000000000400000000000030000000000007000000000a101000005204120000000400402000000052041200000000000000500000000c1100000000000000a00000001041000000000108103000000010010300000000121020000000000005
  | 6, 14 => 0x12101000000000a101000005010d200000000000000900000000000030000052041200000000000000a00000000000000000000000005000000000000a0000000000006000000000000600000000000010000000000004000000000000700000540412000000000000009000005340620000000530812010000000000000000005408120200000000000050000054041200000000000e102000000004110000000435002000000000000007000000000210200000000000050000052041200000000010d102000000010c100
  | 6, 15 => 0x524062000000000000007000000000000100000000000030000000081102000000000000500000000c0101000000000a100000000000210000000000000030000000000007000000000000a000000010910100000510c1200000000000a10200000000000010000000000005000005308120200000510c1200000000000a1010000000000006000000000000200000000000080000000000003000000000000400000000000010000053440200000000080a2000000000002101000000000000400000000000020000000000003
  | 6, 16 => 0x4000000000000000000304c02000000000000005000005100e2000000000000005000000008110100000000000070000000000007000000000000a0000000000005000000000000a0000054081202000000000000500000310c520000000000801010000053041200000005408120100000000000050000053081201000002048020100000000000020000000080100000000000000400000520412000000000002102000000000e100000005110120000000304c020200000000121020000000002101000005110d200
  | 6, 17 => 0x3000000000000400000001081000000000000004000000000000a00000104402000000053041200000005404120000000001001000000042109201000000000000300000001091020000000000003000000000a102000000380a20000000534062000000050085200000000000000300000000c81010000052105200000005404020000000000000080000000000000000000000a102000005310520000000000000030000000000000000000000000500000000000000000000000000000000000a1010000000100102
  | 6, 18 => 0xa0000050012200000005150c200000000000000200000540412000000000000007000000010010400000000c91020000000000000000000590420000000000000090000053508200000004050020100000000000040000000000009000005204120000000000000060000000000005000005150c2000000000000005000000008010200000510812010000000000007000000000a102000005340220000000058c5200000000008010200000000000090000000100103000000180e20000000000000040000052041200
  | 6, 19 => 0x300000000c91020000020480202000000000000100000058c5200000000000000200000514c02000000000000007000000010110100000001011010000052041200000005200620000000008122000000000000001000000008010200000000000050000053081201000000000000a000000000e101000000180a2000000000080101000000000000800000524402000000000000004000005348020000000540c12000000020480201000000000000a0000051402200000000000000600000000000020000010440200
  | 6, 20 => 0xe102000000000000500000000000040000000000005000000000000700000104402000000000000006000005108120200000310c5200000005404020000000000000030000041100200000000000000a00000000000060000000012101000005204120000000000000050000000000007000000008010100000058402000000000000006000005308120100000000000040000000000003000000000000a0000053085200000000000000a0000000000009000000380a200000000000a10000000000000090000000000002
  | 6, 21 => 0x514802000000000081101000000010c103000000000000a000002048020200000514c82000000000000000000000010910100000540852000000005841200000005348020100000510812010000000000003000005404120000000000000030000000080101000000000000700000520412000000000000005000000000000700000000000040000000109101000000000000400000000021010000050006200000000000a102000000000a10200000515002000000000080101000000000000200000000000040000000000005
  | 6, 22 => 0x2000000000000300000000411000000053041200000000008110200000000000060000000105100000000000a101000005350420000000204802010000000000000000005204120000000000000030000042109201000000000000800000000000030000000000005000005050420000000320c920200000304c02000000000000004000000000000a000005108120100000000c9102000000180a2000000053504200000005050c200000000010d10100000000000090000000040100000000000000100000000c0101
  | 6, 23 => 0xc510000000405002010000000000001000000000e10200000000000060000000101101000005108120200000304c02000000000000003000005140220000000104402000000000109101000000000000a000000004110000000400402000000000000003000005150c200000000000000900000000000020000054002200000000000a10200000000000030000000000009000000000a1010000053504200000000010d102000000000000600000504c42000000010440200000000000000300000000000060000000000004
  | 6, 24 => 0xc9101000000010910100000000c9100000000000000300000000c110200000510812020000000000003000005100e20000000000000050000000000006000000480e200000005304120000000000000090000000000006000005210d20000000500c520000000001091020000000000005000005010520000000000000040000052500202000000000000a0000000000002000005110920000000000000020000000000007000000000000100000535002000000000000003000000000000500000000000010000051500200
  | 6, 25 => 0x6000000000000500000000000010000054041200000005408120100000000000050000020480202000000010d1000000000109101000000000a1020000010440200000000000e10100000000021000000000000009000000001210200000000000040000000000007000000000000300000058c420000000534402000000042109201000000000000300000310c520000000104402000000000000002000000000000400000000000010000000000004000000000000a000000000000500000510022000000000006100
  | 6, 26 => 0x300000058c12000000000081101000005108120200000540c120000000510c9200000000000000100000525002010000000041100000000010110100000000000050000000000006000000000000900000515082000000054406200000000181220000000514022000000000000006000000000000a0000000000003000005400620000000310c5200000000008110100000000000030000000081101000000000000a00000540c520000000520412000000000101101000000000000400000540c520000000310c5200
  | 6, 27 => 0x514c82000000000000003000000000000000000400402000000020480202000000590020000000000811010000000000004000005304120000000304c02000000000000002000000000000900000000801020000000000003000005400620000000000000050000053406200000000000a1020000042109201000000000e1020000053402200000000000000500000520c5200000000080e200000000010910100000530062000000000000003000000000000400000310c5200000005310520000000000121000000000000007
  | 6, 28 => 0x5000000000000000000000c910100000000000060000000000005000000000a101000005000e200000005210520000000000000040000053402200000000000000700000000000050000000108102000000000000500000000c81020000000000006000005348420000000520c1200000005040620000000000c01020000000000006000000000000700000304c0200
  | 7, 0 => 0x700000000c8102000000000000300000000000010000000108100000000000000300000000c010200000001001000000000002100000000000000100000000811010000000000004000000010910100000000c510000000000061000000000000001000000000a1000000000000001000000000a1000000000000005000000000000200000000c810100000000000060000000000004000000000e1020000000108100000000000210100000000c01000000000080100000000000a100000000000e1000000000000001
  | 7, 1 => 0xc510000000000000020000000080100000000000000200000001001000000000000006000000000e1020000000006100000000000000400000000000030000000000001000000000e100000000000000400000000000010000000000000000000008010000000000c51000000000006100000000000000700000000c41000000000002102000000000000700000000000030000000108102000000000e100000000000000300000000c110200000000021000000000000002000000010810200000000000050000000000002
  | 7, 2 => 0x10c100000000000e1000000000109101000000010810000000000000030000000000003000000000000700000001001000000000000001000000000000000000000c51000000000000002000000000a100000000000e101000000000210000000000c110000000000000070000000104100000000000000200000000c4100000000010010200000000000050000000002100000000010c10200000000c010000000000c01000000000000007000000000000300000001081000000000000002000000000a1020000000000003
  | 7, 3 => 0x12100000000000000200000000801020000000002101000000000e10200000000000020000000041100000000000210000000000000070000000084100000000000000100000000000070000000040100000000000210200000000c1100000000010410000000000c8100000000000000200000000c4100000000000a10100000000841000000000108100000000000a1000000000100102000000000000500000000c0100000000010010000000000000010000000081101000000000e10100000000000030000000000001
  | 7, 4 => 0x80100000000000000300000000000050000000006100000000000e1000000000000003000000000000300000000121010000000012100000000010110100000000000040000000000002000000000000300000000c010100000000801010000000000000000000000000200000000c1100000000010c1010000000108101000000000210000000000c51000000000041100000000000000700000001001000000000000000000000010c100000000000610000000000c810000000000000020000000012101000000000a100
  | 7, 5 => 0x100000000021000000000109101000000000e100000000000a101000000000000300000000000010000000000001000000001210000000000811010000000000000000000000e10200000000c5100000000000000200000000021000000000000002000000000000a0000000000003000000000000200000000411000000000100100000000000000700000000000020000000100102000000000000500000000c910200000000000030000000002100000000000000600000000c8101000000000a1000000000000003
  | 7, 6 => 0x12100000000010010000000000000050000000040100000000000000700000000c8100000000000210000000001041000000000041100000000004010000000000c8100000000000000a000000000e100000000000000100000000c5100000000000000400000000061000000000002100000000000e1000000000109101000000000000100000000000010000000000002000000000000400000000000050000000081102000000010810000000000000070000000006100000000010010000000000801000000000006100
  | 7, 7 => 0xc510000000000000010000000000000000000000a1000000000006100000000008410000000000121010000000002100000000000210200000000c01020000000012102000000000e1000000000100100000000000a10100000000811020000000000002000000004010000000000000070000000084100000000000000400000000c9102000000000610000000000000020000000000003000000000000500000000000030000000000002000000000000300000000c5100000000000000500000000000000000000108100
  | 7, 8 => 0x841000000000041100000000000610000000000811010000000100101000000000000a0000000000007000000000000200000000000030000000000004000000000000200000000000030000000000007000000000000500000000000030000000000006000000000000100000000c9102000000008010100000000c5100000000000a10200000000000030000000000005000000010c10100000000000000000000081101000000000e10000000000061000000000000002000000000210100000000c01000000000108100
  | 7, 9 => 0x108101000000000000500000000000030000000100101000000001210000000000811020000000000005000000010c1000000000000003000000000000100000000000030000000040100000000000000000000000000030000000041100000000000a1020000000012100000000000a10100000000841000000000000000000000000e1010000000002100000000000000400000000c8101000000000000200000000c1100000000010410000000000c010000000000c41000000000000003000000000000500000000c0100
  | 7, 10 => 0x401000000000000001000000000210100000000000010000000000003000000000000200000000c8100000000000000300000000000060000000041100000000000000300000001081000000000000006000000004110000000000000020000000000004000000000000300000000000000000000084100000000000e1000000000000003000000000a10100000000c910200000000000050000000012102000000000210200000000c010000000001011010000000000001000000000000000000000000040000000000001
  | 7, 11 => 0x8010000000000021000000000000003000000000e100000000000000100000000021010000000040100000000000000300000000121000000000000004000000000000200000000c81000000000000003000000000000a000000001210200000000121000000000100102000000000210000000000c5100000000000a10100000000c010000000000061000000000000005000000000000300000000c81000000000080100000000000e1000000000081102000000000a101000000010410000000000000050000000041100
  | 7, 12 => 0x500000000c01000000000100101000000010c10200000000c110000000000401000000000104100000000001210100000000c410000000000c8100000000000210000000000c010000000000121010000000080100000000000000100000000c5100000000010c100000000000210100000001041000000000006100000000000a102000000000e10000000000c110200000000c8101000000000000300000000000050000000000001000000000000500000000061000000000000003000000000000a0000000000002
  | 7, 13 => 0xa10200000000c510000000000000020000000002101000000000000600000000000070000000000002000000000610000000000000030000000000003000000001210100000001081000000000000007000000000000300000001001000000000081102000000000000500000000c1100000000008010100000000000010000000000001000000010410000000000061000000000084100000000000000400000000c41000000000006100000000010c101000000000000200000000c0101000000000210200000000c8101
  | 7, 14 => 0x2000000010810100000000121000000000040100000000000a10100000001001010000000002100000000000000100000000c81000000000000001000000000000300000000000030000000000001000000000610000000000000020000000041100000000000000400000000021020000000002100000000000e1000000000084100000000010c1000000000000001000000000000100000000000050000000002100000000010c10000000000000000000000000001000000000000200000000121020000000000003
  | 7, 15 => 0xe10000000000000030000000012101000000000a10200000000801000000000000009000000000a10000000000000010000000080102000000000e100000000004110000000000000020000000002100000000000000200000000841000000000000007000000000a100000000000000100000000021000000000000005000000000000600000000000040000000000001000000000e1020000000084100000000000000300000000000060000000000006000000000e100000000000000600000001011010000000000001
  | 7, 16 => 0x1210000000000801010000000000003000000000a1020000000000002000000010c1010000000006100000000000e10100000000000040000000000003000000000e1000000000000003000000000210000000000121010000000000007000000000210200000000c41000000000080101000000010c1010000000000002000000000000100000000061000000000000003000000000000500000000801000000000000003000000000000a000000010010000000000000010000000000006000000000e1000000000012100
  | 7, 17 => 0x600000000c1100000000000a101000000010410000000000000020000000000006000000000000300000000c010100000000c410000000000000010000000000003000000000e100000000000000700000000c010000000000000070000000108100000000000000200000000121010000000000005000000000000500000001001000000000002100000000000000700000000000030000000108100000000000e1000000000040100000000000000300000001001000000000000003000000000210100000000c8100
  | 7, 18 => 0x100000000c8100000000000e10000000000000050000000084100000000000a1010000000000005000000000000300000000061000000000002100000000000e1000000000000004000000010c100000000000000400000000000020000000000001000000000a10100000000c11000000000080102000000010410000000000c410000000000000020000000000004000000000000600000000c0100000000000000200000000401000000000006100000000000000700000000c81000000000000006000000000e102
  | 7, 19 => 0x10110100000000000050000000084100000000000000100000001081010000000000007000000000a1020000000100101000000000610000000000c1100000000010410000000000000040000000000005000000008010200000000c4100000000000a100000000000610000000000000010000000040100000000000000200000000c010000000000c510000000000c810000000000000010000000000006000000010c10000000000000010000000000001000000000000100000000401000000000002100000000000e102
  | 7, 20 => 0xe102000000008010000000000c010000000000000030000000000005000000000e1000000000000003000000000a102000000000000200000000000000000000000004000000000610000000000000050000000000005000000000000100000000021000000000080100000000000610000000001091010000000000004000000010c10000000000000060000000000007000000000e100000000010c1000000000000002000000000000500000000000030000000000003000000000000000000000000030000000002100
  | 7, 21 => 0x4110000000000c1102000000000e1000000000108102000000000e10000000000c81020000000002101000000010c1000000000000003000000010810000000000c0102000000010c101000000004110000000000000030000000100100000000000000400000000000020000000002100000000000210200000000000020000000000007000000000000500000000000020000000080102000000000000400000000000020000000000005000000000000500000000c1100000000010410000000000c41000000000000009
  | 7, 22 => 0x100101000000010c10000000000c51000000000081101000000000e10000000000c8100000000000e10200000000c51000000000000004000000000a102000000010c102000000010110100000000c81020000000000002000000000000100000001081010000000000002000000010010100000000c010100000000401000000000108100000000000000500000000121000000000000003000000004110000000000c81000000000100100000000001210100000000000010000000080100000000000000a0000000000003
  | 7, 23 => 0x5000000000000600000000000010000000000005000000000000400000000841000000000080100000000000610000000000c1100000000000000100000000000030000000006100000000010c100000000000e1000000000000005000000010810000000000c11000000000040100000000010410000000000000010000000000003000000010010000000000c810000000000c4100000000010110100000000401000000000000005000000000000100000000c010000000000c410000000001081010000000002100
  | 7, 24 => 0x300000000000000000000000002000000000000000000000c110200000001091010000000108102000000000000300000000c910200000000c8102000000000a100000000000e10200000000c010200000000c1100000000000000500000000061000000000000003000000000000400000001041000000000000000000000010c10000000000c41000000000000005000000000210200000000c0100000000000000100000000000020000000000001000000000000300000000000060000000000001000000000a100
  | 7, 25 => 0xc410000000000c01020000000000003000000000210100000000c0100000000000a101000000008010100000000c01010000000000004000000010c10200000000c110000000000000090000000104100000000000000700000000c4100000000001210100000000841000000000108100000000000000500000000c0100000000010c100000000010010000000000c1100000000000000500000000000040000000002100000000000000500000000061000000000000001000000000210100000000000050000000000001
  | 7, 26 => 0x10c1000000000000005000000000000400000000000050000000012100000000008010000000000841000000000080100000000010c1000000000000002000000000000400000000c01010000000000002000000000e10000000000021010000000100102000000000e101000000001210000000000000050000000041100000000000e100000000001210100000000c1102000000010810200000000c1100000000000a1000000000002100000000000000400000000c8102000000010410000000000411000000000000004
  | 7, 27 => 0x2102000000004010000000000000050000000000001000000000000100000000c8101000000000000600000000c4100000000010c102000000000210000000000061000000000000005
  | 8, 0 => 0x2000000000000000000000000000000000000001000000000000100000000000020000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000200000000000020000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n6 roots_n6 8 s ws hint
  | 1 => checkCutEntry dom_n8 roots_n8 7 s ws hint
  | 2 => checkCutEntry dom_n9 roots_n9 7 s ws hint
  | 3 => checkCutEntry dom_n10 roots_n10 6 s ws hint
  | 4 => checkCutEntry dom_n12 roots_n12 6 s ws hint
  | 5 => checkCutEntry dom_n13 roots_n13 6 s ws hint
  | 6 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 7 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 8 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 9 => checkCutEntry dom_n14 roots_n14 5 s ws hint
  | 10 => checkCutEntry dom_n15 roots_n15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 146 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 146 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) z6_32) z6_48) z6_64) z6_80) z6_96) z6_112) z6_128) z6_144)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 175 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 175 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) z7_32) z7_48) z7_64) z7_80) z7_96) z7_112) z7_128) z7_144) z7_160)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit


def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega


def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_77964__k10_aux

open PEqualNP.Outside.V_meta_77964__k10_aux in
theorem PEqualNP.Outside.V_meta_77964__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548206765899776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨upper, lower⟩
