import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3114

open Classical

section BasicDefs

def ok3 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v → f u ≠ f v

def IsCol3 {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

def DiamondFree {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ x y z1 z2 : Fin n, H.Adj x y → H.Adj x z1 → H.Adj y z1 → H.Adj x z2 → H.Adj y z2 → z1 = z2

noncomputable def count3 (n : ℕ) : ℕ :=
  let gs := (Finset.univ : Finset (SimpleGraph (Fin n)))
  (gs.image (fun G => gs.filter (fun J => ok3 (G ⊔ J)))).card

lemma fin3_eq_of_ne_pair :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide

lemma k4_not_ok3 {n : ℕ} (G : SimpleGraph (Fin n)) (a b x y : Fin n)
    (hab : G.Adj a b) (hax : G.Adj a x) (hay : G.Adj a y)
    (hbx : G.Adj b x) (hby : G.Adj b y) (hxy : G.Adj x y) : ¬ ok3 G := by
  rintro ⟨f, hf⟩
  have h1 : f a ≠ f b := hf a b hab
  have h2 : f a ≠ f x := hf a x hax
  have h3 : f a ≠ f y := hf a y hay
  have h4 : f b ≠ f x := hf b x hbx
  have h5 : f b ≠ f y := hf b y hby
  have h6 : f x ≠ f y := hf x y hxy
  exact h6 (fin3_eq_of_ne_pair (f a) (f b) (f x) (f y) h1 h2.symm h4.symm h3.symm h5.symm)

end BasicDefs

section LowerBound

def bipGraph (n : ℕ) (S : Finset (Fin (n / 2) × Fin (n - n / 2))) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (hu : u.val < n / 2) (hv : ¬ v.val < n / 2),
      (⟨u.val, hu⟩, ⟨v.val - n / 2, by have := v.isLt; omega⟩) ∈ S) ∨
    (∃ (hv : v.val < n / 2) (hu : ¬ u.val < n / 2),
      (⟨v.val, hv⟩, ⟨u.val - n / 2, by have := u.isLt; omega⟩) ∈ S)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact h2 h1⟩

def diamondGraph {n : ℕ} (a b x y : Fin n) (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) : SimpleGraph (Fin n) where
  Adj u v :=
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨
    (u = x ∧ v = a) ∨ (u = a ∧ v = x) ∨
    (u = x ∧ v = b) ∨ (u = b ∧ v = x) ∨
    (u = y ∧ v = a) ∨ (u = a ∧ v = y) ∨
    (u = y ∧ v = b) ∨ (u = b ∧ v = y)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hxy h
    · exact hxy.symm h
    · exact hax.symm h
    · exact hax h
    · exact hbx.symm h
    · exact hbx h
    · exact hay.symm h
    · exact hay h
    · exact hby.symm h
    · exact hby h⟩

lemma bipGraph_sep {n : ℕ} (hn : 4 ≤ n)
    (S1 S2 : Finset (Fin (n / 2) × Fin (n - n / 2))) (hsub : ¬ S1 ⊆ S2) :
    ∃ J : SimpleGraph (Fin n), ok3 (bipGraph n S2 ⊔ J) ∧ ¬ ok3 (bipGraph n S1 ⊔ J) := by
  obtain ⟨⟨p, q⟩, hp1, hp2⟩ := Finset.not_subset.mp hsub
  let a : Fin n := ⟨p.val, by have := p.isLt; omega⟩
  let b : Fin n := ⟨n / 2 + q.val, by have := q.isLt; omega⟩
  let x : Fin n := ⟨if p.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  let y : Fin n := ⟨n / 2 + (if q.val = 0 then 1 else 0), by split_ifs <;> omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hax : a ≠ x := by intro h; have := congrArg Fin.val h; dsimp [a, x] at this; split_ifs at this <;> omega
  have hay : a ≠ y := by intro h; have := congrArg Fin.val h; dsimp [a, y] at this; split_ifs at this <;> omega
  have hbx : b ≠ x := by intro h; have := congrArg Fin.val h; dsimp [b, x] at this; split_ifs at this <;> omega
  have hby : b ≠ y := by intro h; have := congrArg Fin.val h; dsimp [b, y] at this; split_ifs at this <;> omega
  have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; split_ifs at this <;> omega
  let J := diamondGraph a b x y hab hax hay hbx hby hxy
  refine ⟨J, ?_, ?_⟩
  · let f : Fin n → Fin 3 := fun u =>
      if u = a ∨ u = b then 0 else if u.val < n / 2 then 1 else 2
    refine ⟨f, ?_⟩
    have hfa : f a = 0 := by simp [f]
    have hfb : f b = 0 := by simp [f]
    have hfx : f x = 1 := by
      have h1 : ¬ (x = a ∨ x = b) := fun h => h.elim hax.symm hbx.symm
      have h2 : x.val < n / 2 := by dsimp [x]; split_ifs <;> omega
      simp [f, h1, h2]
    have hfy : f y = 2 := by
      have h1 : ¬ (y = a ∨ y = b) := fun h => h.elim hay.symm hby.symm
      have h2 : ¬ y.val < n / 2 := by dsimp [y]; split_ifs <;> omega
      simp [f, h1, h2]
    intro u v huv
    rcases huv with huv | huv
    · have hnotab : ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a) := by
        constructor
        · rintro ⟨rfl, rfl⟩
          rcases huv with ⟨hu, hv, hm⟩ | ⟨hv, hu, hm⟩
          · have hpeq : (⟨a.val, hu⟩ : Fin (n / 2)) = p := Fin.ext rfl
            have hqeq : (⟨b.val - n / 2, by have := b.isLt; omega⟩ : Fin (n - n / 2)) = q := by
              apply Fin.ext; dsimp [b]; omega
            rw [hpeq, hqeq] at hm; exact hp2 hm
          · dsimp [a] at hu; omega
        · rintro ⟨rfl, rfl⟩
          rcases huv with ⟨hu, hv, hm⟩ | ⟨hv, hu, hm⟩
          · dsimp [b] at hu; omega
          · have hpeq : (⟨a.val, hv⟩ : Fin (n / 2)) = p := Fin.ext rfl
            have hqeq : (⟨b.val - n / 2, by have := b.isLt; omega⟩ : Fin (n - n / 2)) = q := by
              apply Fin.ext; dsimp [b]; omega
            rw [hpeq, hqeq] at hm; exact hp2 hm
      rcases huv with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
      · have hua : u ≠ b := by intro h; subst h; dsimp [b] at hu; omega
        have hvb : v ≠ a := by intro h; subst h; dsimp [a] at hv; omega
        by_cases h1 : u = a
        · subst h1
          have h2 : v ≠ b := fun h => hnotab.1 ⟨rfl, h⟩
          have hfv : f v = 2 := by simp [f, hvb, h2, hv]
          rw [hfa, hfv]; decide
        · have hfu : f u = 1 := by simp [f, h1, hua, hu]
          by_cases h2 : v = b
          · subst h2; rw [hfu, hfb]; decide
          · have hfv : f v = 2 := by simp [f, hvb, h2, hv]
            rw [hfu, hfv]; decide
      · have hvb : v ≠ b := by intro h; subst h; dsimp [b] at hv; omega
        have hua : u ≠ a := by intro h; subst h; dsimp [a] at hu; omega
        by_cases h1 : v = a
        · subst h1
          have h2 : u ≠ b := fun h => hnotab.2 ⟨h, rfl⟩
          have hfu : f u = 2 := by simp [f, hua, h2, hu]
          rw [hfu, hfa]; decide
        · have hfv : f v = 1 := by simp [f, h1, hvb, hv]
          by_cases h2 : u = b
          · subst h2; rw [hfb, hfv]; decide
          · have hfu : f u = 2 := by simp [f, hua, h2, hu]
            rw [hfu, hfv]; decide
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hfx, hfy]; decide
      · rw [hfy, hfx]; decide
      · rw [hfx, hfa]; decide
      · rw [hfa, hfx]; decide
      · rw [hfx, hfb]; decide
      · rw [hfb, hfx]; decide
      · rw [hfy, hfa]; decide
      · rw [hfa, hfy]; decide
      · rw [hfy, hfb]; decide
      · rw [hfb, hfy]; decide
  · apply k4_not_ok3 (bipGraph n S1 ⊔ J) a b x y
    · left; left
      refine ⟨p.isLt, by dsimp [b]; omega, ?_⟩
      have hpeq : (⟨a.val, p.isLt⟩ : Fin (n / 2)) = p := Fin.ext rfl
      have hqeq : (⟨b.val - n / 2, by have := b.isLt; omega⟩ : Fin (n - n / 2)) = q := by
        apply Fin.ext; dsimp [b]; omega
      rw [hpeq, hqeq]; exact hp1
    · right; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · right; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
    · right; exact Or.inl ⟨rfl, rfl⟩

lemma lower_bound (n : ℕ) (hn : 4 ≤ n) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ count3 n := by
  dsimp [count3]
  let gs := (Finset.univ : Finset (SimpleGraph (Fin n)))
  let mapS : Finset (Fin (n / 2) × Fin (n - n / 2)) → Finset (SimpleGraph (Fin n)) :=
    fun S => gs.filter (fun J => ok3 (bipGraph n S ⊔ J))
  have hinj : Function.Injective mapS := by
    intro S1 S2 heq
    by_contra hne
    have hnot : ¬ S1 ⊆ S2 ∨ ¬ S2 ⊆ S1 := by
      by_contra h; push Not at h; exact hne (Finset.Subset.antisymm h.1 h.2)
    rcases hnot with h12 | h21
    · obtain ⟨J, hok2, hnot1⟩ := bipGraph_sep hn S1 S2 h12
      have hmem2 : J ∈ mapS S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok2⟩
      rw [← heq] at hmem2
      exact hnot1 (Finset.mem_filter.mp hmem2).2
    · obtain ⟨J, hok1, hnot2⟩ := bipGraph_sep hn S2 S1 h21
      have hmem1 : J ∈ mapS S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok1⟩
      rw [heq] at hmem1
      exact hnot2 (Finset.mem_filter.mp hmem1).2
  have hsub : Finset.univ.image mapS ⊆ gs.image (fun G => gs.filter (fun J => ok3 (G ⊔ J))) := by
    intro X hX
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_image.mpr ⟨bipGraph n S, Finset.mem_univ _, rfl⟩
  calc 2 ^ ((n / 2) * (n - n / 2))
      = (Finset.univ : Finset (Finset (Fin (n / 2) × Fin (n - n / 2)))).card := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ = (Finset.univ.image mapS).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (gs.image (fun G => gs.filter (fun J => ok3 (G ⊔ J)))).card := Finset.card_le_card hsub

end LowerBound

section ReductionToDiamondFree

def forcedEq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ f : Fin n → Fin 3, IsCol3 G f → f u = f v

def forcedNe {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ f : Fin n → Fin 3, IsCol3 G f → f u ≠ f v

noncomputable def repFn {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : Fin n :=
  (Finset.univ.filter (forcedEq G u)).min' (⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩)

lemma repFn_forcedEq {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    forcedEq G u (repFn G u) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

lemma repFn_eq_of_forcedEq {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (h : forcedEq G u v) : repFn G u = repFn G v := by
  have hset : Finset.univ.filter (forcedEq G u) = Finset.univ.filter (forcedEq G v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huw f hf; exact (h f hf).symm.trans (huw f hf)
    · intro hvw f hf; exact (h f hf).trans (hvw f hf)
  dsimp [repFn]
  congr 1

lemma repFn_idem {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    repFn G (repFn G u) = repFn G u :=
  (repFn_eq_of_forcedEq G (repFn_forcedEq G u)).symm

def quotGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := repFn G u = u ∧ repFn G v = v ∧ forcedNe G u v ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, hne, huv⟩ => ⟨hv, hu, fun f hf => (hne f hf).symm, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, huu⟩ => huu rfl⟩

lemma quotGraph_diamondFree {n : ℕ} (G : SimpleGraph (Fin n)) :
    DiamondFree (quotGraph G) := by
  intro x y z1 z2 hxy hxz1 hyz1 hxz2 hyz2
  have heq : forcedEq G z1 z2 := by
    intro f hf
    exact fin3_eq_of_ne_pair (f x) (f y) (f z1) (f z2)
      (hxy.2.2.1 f hf) (hxz1.2.2.1 f hf).symm (hyz1.2.2.1 f hf).symm
      (hxz2.2.2.1 f hf).symm (hyz2.2.2.1 f hf).symm
  have hr := repFn_eq_of_forcedEq G heq
  rw [hxz1.2.1, hxz2.2.1] at hr
  exact hr

lemma isCol3_iff_rep_quot {n : ℕ} (G : SimpleGraph (Fin n)) (hok : ok3 G) (f : Fin n → Fin 3) :
    IsCol3 G f ↔ (∀ u, f u = f (repFn G u)) ∧ IsCol3 (quotGraph G) f := by
  constructor
  · intro hf
    refine ⟨fun u => repFn_forcedEq G u f hf, ?_⟩
    intro u v huv
    exact huv.2.2.1 f hf
  · rintro ⟨hrep, hq⟩
    intro u v huv
    have hne : forcedNe G u v := fun g hg => hg u v huv
    have hne_rep : forcedNe G (repFn G u) (repFn G v) := by
      intro g hg
      rw [← repFn_forcedEq G u g hg, ← repFn_forcedEq G v g hg]
      exact hne g hg
    have hru_ne_rv : repFn G u ≠ repFn G v := by
      intro heq
      obtain ⟨g, hg⟩ := hok
      exact hne_rep g hg (congrArg g heq)
    have hadj : (quotGraph G).Adj (repFn G u) (repFn G v) :=
      ⟨repFn_idem G u, repFn_idem G v, hne_rep, hru_ne_rv⟩
    rw [hrep u, hrep v]
    exact hq (repFn G u) (repFn G v) hadj

lemma count_le_one_add_diamondFree (n : ℕ) :
    let df := (Finset.univ : Finset (SimpleGraph (Fin n))).filter DiamondFree
    count3 n ≤ 1 + n ^ n * df.card := by
  intro df
  dsimp [count3]
  let gs := (Finset.univ : Finset (SimpleGraph (Fin n)))
  let fCont : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin n)) :=
    fun G => gs.filter (fun J => ok3 (G ⊔ J))
  let goodG := gs.filter ok3
  let badG := gs.filter (fun G => ¬ ok3 G)
  have hsplit : gs.image fCont = goodG.image fCont ∪ badG.image fCont := by
    ext X
    simp only [gs, goodG, badG, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨G, rfl⟩
      by_cases h : ok3 G
      · exact Or.inl ⟨G, h, rfl⟩
      · exact Or.inr ⟨G, h, rfl⟩
    · rintro (⟨G, _, rfl⟩ | ⟨G, _, rfl⟩) <;> exact ⟨G, rfl⟩
  have hbad_le : (badG.image fCont).card ≤ 1 := by
    have hsub : badG.image fCont ⊆ {∅} := by
      intro X hX
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hX
      have hnok : ¬ ok3 G := (Finset.mem_filter.mp hG).2
      rw [Finset.mem_singleton]
      ext J
      simp only [fCont, gs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨f, hf⟩
      exact hnok ⟨f, fun u v huv => hf u v (Or.inl huv)⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  let enc : SimpleGraph (Fin n) → (Fin n → Fin n) × SimpleGraph (Fin n) :=
    fun G => (repFn G, quotGraph G)
  have henc_sub : goodG.image enc ⊆ (Finset.univ : Finset (Fin n → Fin n)) ×ˢ df := by
    intro p hp
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, quotGraph_diamondFree G⟩⟩
  have hgood_le : (goodG.image fCont).card ≤ (goodG.image enc).card := by
    have hfactor : ∀ G1 ∈ goodG, ∀ G2 ∈ goodG, enc G1 = enc G2 → fCont G1 = fCont G2 := by
      intro G1 hG1 G2 hG2 heq
      have hok1 : ok3 G1 := (Finset.mem_filter.mp hG1).2
      have hok2 : ok3 G2 := (Finset.mem_filter.mp hG2).2
      have hrep : repFn G1 = repFn G2 := congrArg Prod.fst heq
      have hq : quotGraph G1 = quotGraph G2 := congrArg Prod.snd heq
      ext J
      simp only [fCont, gs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : ∀ f : Fin n → Fin 3, IsCol3 G1 f ↔ IsCol3 G2 f := by
        intro f
        rw [isCol3_iff_rep_quot G1 hok1 f, isCol3_iff_rep_quot G2 hok2 f, hrep, hq]
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨f, fun u v huv => ?_⟩
        rcases huv with h2 | hJ
        · exact ((hiff f).mp (fun a b hab => hf a b (Or.inl hab))) u v h2
        · exact hf u v (Or.inr hJ)
      · rintro ⟨f, hf⟩
        refine ⟨f, fun u v huv => ?_⟩
        rcases huv with h1 | hJ
        · exact ((hiff f).mpr (fun a b hab => hf a b (Or.inl hab))) u v h1
        · exact hf u v (Or.inr hJ)
    let dec : (Fin n → Fin n) × SimpleGraph (Fin n) → Finset (SimpleGraph (Fin n)) :=
      fun p => if h : ∃ G ∈ goodG, enc G = p then fCont (Classical.choose h) else ∅
    have himg_sub : goodG.image fCont ⊆ (goodG.image enc).image dec := by
      intro X hX
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hX
      refine Finset.mem_image.mpr ⟨enc G, Finset.mem_image_of_mem enc hG, ?_⟩
      dsimp [dec]
      have hex : ∃ G' ∈ goodG, enc G' = enc G := ⟨G, hG, rfl⟩
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      exact hfactor _ hspec.1 G hG hspec.2
    exact (Finset.card_le_card himg_sub).trans Finset.card_image_le
  calc (gs.image fCont).card
      = (goodG.image fCont ∪ badG.image fCont).card := by rw [hsplit]
    _ ≤ (goodG.image fCont).card + (badG.image fCont).card := Finset.card_union_le _ _
    _ ≤ (goodG.image enc).card + 1 := Nat.add_le_add hgood_le hbad_le
    _ ≤ ((Finset.univ : Finset (Fin n → Fin n)) ×ˢ df).card + 1 :=
        Nat.add_le_add_right (Finset.card_le_card henc_sub) 1
    _ = 1 + n ^ n * df.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        omega

end ReductionToDiamondFree

section KkkPackingAndResidue

def IsKkkPack {n : ℕ} (H : SimpleGraph (Fin n)) (k t : ℕ)
    (A B : Fin t → Finset (Fin n)) : Prop :=
  (∀ i, (A i).card = k ∧ (B i).card = k) ∧
  (∀ i, Disjoint (A i) (B i)) ∧
  (∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
  (∀ i, ∀ a ∈ A i, ∀ b ∈ B i, H.Adj a b)

lemma pack_bound {n k t : ℕ} {H : SimpleGraph (Fin n)} {A B : Fin t → Finset (Fin n)}
    (hp : IsKkkPack H k t A B) : 2 * k * t ≤ n := by
  have hcard : (Finset.univ.biUnion (fun i : Fin t => A i ∪ B i)).card = 2 * k * t := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ i : Fin t, (A i ∪ B i).card = 2 * k := by
        intro i
        rw [Finset.card_union_of_disjoint (hp.2.1 i), (hp.1 i).1, (hp.1 i).2]
        omega
      simp [hterm, mul_comm]
    · intro i _ j _ hij; exact hp.2.2.1 i j hij
  have hle : (Finset.univ.biUnion (fun i : Fin t => A i ∪ B i)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion (fun i : Fin t => A i ∪ B i))
  omega

def HasKkk {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ A B : Finset (Fin n), A ⊆ R ∧ B ⊆ R ∧ A.card = k ∧ B.card = k ∧
    Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, H.Adj a b

lemma exists_maximal_pack {n k : ℕ} (hk : 1 ≤ k) (H : SimpleGraph (Fin n)) :
    ∃ t ≤ n, ∃ A B : Fin t → Finset (Fin n),
      IsKkkPack H k t A B ∧
      ¬ HasKkk H k (Finset.univ \ Finset.univ.biUnion (fun i : Fin t => A i ∪ B i)) := by
  let P : ℕ → Prop := fun t => ∃ A B : Fin t → Finset (Fin n), IsKkkPack H k t A B
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0,
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  let t := Nat.findGreatest P n
  have ht_le : t ≤ n := Nat.findGreatest_le n
  have hPt : P t := Nat.findGreatest_spec (Nat.zero_le n) hP0
  obtain ⟨A, B, hp⟩ := hPt
  refine ⟨t, ht_le, A, B, hp, ?_⟩
  rintro ⟨A', B', hAR, hBR, hAc, hBc, hABd, hABe⟩
  let A1 : Fin (t + 1) → Finset (Fin n) := fun i =>
    if hi : i.val < t then A ⟨i.val, hi⟩ else A'
  let B1 : Fin (t + 1) → Finset (Fin n) := fun i =>
    if hi : i.val < t then B ⟨i.val, hi⟩ else B'
  have hp1 : IsKkkPack H k (t + 1) A1 B1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; dsimp [A1, B1]; split_ifs with hi
      · exact hp.1 ⟨i.val, hi⟩
      · exact ⟨hAc, hBc⟩
    · intro i; dsimp [A1, B1]; split_ifs with hi
      · exact hp.2.1 ⟨i.val, hi⟩
      · exact hABd
    · intro i j hij
      dsimp [A1, B1]
      by_cases hi : i.val < t <;> by_cases hj : j.val < t
      · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hj, dite_eq_left hj]
        exact hp.2.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (congrArg (fun z : Fin t => z.val) h)))
      · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_right hj, dite_eq_right hj]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hmemU : v ∈ Finset.univ.biUnion (fun idx : Fin t => A idx ∪ B idx) :=
          Finset.mem_biUnion.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hv1⟩
        have hmemR : v ∈ Finset.univ \ Finset.univ.biUnion (fun idx : Fin t => A idx ∪ B idx) := by
          rcases Finset.mem_union.mp hv2 with h | h
          · exact hAR h
          · exact hBR h
        exact (Finset.mem_sdiff.mp hmemR).2 hmemU
      · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_left hj, dite_eq_left hj]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hmemU : v ∈ Finset.univ.biUnion (fun idx : Fin t => A idx ∪ B idx) :=
          Finset.mem_biUnion.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hv2⟩
        have hmemR : v ∈ Finset.univ \ Finset.univ.biUnion (fun idx : Fin t => A idx ∪ B idx) := by
          rcases Finset.mem_union.mp hv1 with h | h
          · exact hAR h
          · exact hBR h
        exact (Finset.mem_sdiff.mp hmemR).2 hmemU
      · exact False.elim (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega)))
    · intro i; dsimp [A1, B1]; split_ifs with hi
      · exact hp.2.2.2 ⟨i.val, hi⟩
      · exact hABe
  have h2kt1 : 2 * k * (t + 1) ≤ n := pack_bound hp1
  have ht1_le : t + 1 ≤ n := by nlinarith
  have hgt : t + 1 ≤ t := Nat.le_findGreatest ht1_le ⟨A1, B1, hp1⟩
  omega

lemma diamondFree_indep_shore {n k : ℕ} {H : SimpleGraph (Fin n)} (hdf : DiamondFree H)
    (hk : 2 ≤ k) {A B : Finset (Fin n)} (hBc : B.card = k)
    (he : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b) {a1 a2 : Fin n} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) :
    ¬ H.Adj a1 a2 := by
  intro hadj
  have h1 : 1 < B.card := by omega
  obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.mp h1
  exact hne (hdf a1 a2 b1 b2 hadj (he a1 ha1 b1 hb1) (he a2 ha2 b1 hb1)
    (he a1 ha1 b2 hb2) (he a2 ha2 b2 hb2))

def ValidBlockNbr {n : ℕ} (A B S : Finset (Fin n)) : Prop :=
  S ⊆ A ∪ B ∧ (S ∩ B = ∅ ∨ S ∩ A = ∅ ∨ ((S ∩ A).card ≤ 1 ∧ (S ∩ B).card ≤ 1))

lemma diamondFree_nbr_valid {n : ℕ} {H : SimpleGraph (Fin n)} (hdf : DiamondFree H)
    {A B : Finset (Fin n)} (he : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b) (v : Fin n) :
    ValidBlockNbr A B ((A ∪ B).filter (H.Adj v)) := by
  set S := (A ∪ B).filter (H.Adj v)
  refine ⟨show (A ∪ B).filter (H.Adj v) ⊆ A ∪ B from Finset.filter_subset _ _, ?_⟩
  by_cases hB : S ∩ B = ∅
  · exact Or.inl hB
  · by_cases hA : S ∩ A = ∅
    · exact Or.inr (Or.inl hA)
    · right; right
      obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      have ha0S := (Finset.mem_inter.mp ha0).1
      have ha0A := (Finset.mem_inter.mp ha0).2
      have hb0S := (Finset.mem_inter.mp hb0).1
      have hb0B := (Finset.mem_inter.mp hb0).2
      have hva0 : H.Adj v a0 := (Finset.mem_filter.mp ha0S).2
      have hvb0 : H.Adj v b0 := (Finset.mem_filter.mp hb0S).2
      constructor
      · refine Finset.card_le_one.mpr ?_
        intro a1 ha1 a2 ha2
        have hv1 : H.Adj v a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).1).2
        have hv2 : H.Adj v a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).1).2
        have h1A := (Finset.mem_inter.mp ha1).2
        have h2A := (Finset.mem_inter.mp ha2).2
        exact hdf v b0 a1 a2 hvb0 hv1 (he a1 h1A b0 hb0B).symm hv2 (he a2 h2A b0 hb0B).symm
      · refine Finset.card_le_one.mpr ?_
        intro b1 hb1 b2 hb2
        have hv1 : H.Adj v b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
        have hv2 : H.Adj v b2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).1).2
        have h1B := (Finset.mem_inter.mp hb1).2
        have h2B := (Finset.mem_inter.mp hb2).2
        exact hdf v a0 b1 b2 hva0 hv1 (he a0 ha0A b1 h1B) hv2 (he a0 ha0A b2 h2B)

lemma sq_succ_le_six_mul_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) * (k + 1) ≤ 6 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m1 =>
      cases m1 with
      | zero => norm_num
      | succ m2 =>
        have hih : (m2 + 3) * (m2 + 3) ≤ 6 * 2 ^ (m2 + 2) := ih (by omega)
        have hstep : (m2 + 4) * (m2 + 4) ≤ 2 * ((m2 + 3) * (m2 + 3)) := by nlinarith
        calc (m2 + 1 + 1 + 1 + 1) * (m2 + 1 + 1 + 1 + 1)
            = (m2 + 4) * (m2 + 4) := by ring
          _ ≤ 2 * ((m2 + 3) * (m2 + 3)) := hstep
          _ ≤ 2 * (6 * 2 ^ (m2 + 2)) := Nat.mul_le_mul_left 2 hih
          _ = 6 * 2 ^ (m2 + 1 + 1 + 1) := by ring

lemma card_validBlockNbr_le {n k : ℕ} (hk : 1 ≤ k) {A B : Finset (Fin n)}
    (hAc : A.card = k) (hBc : B.card = k) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (ValidBlockNbr A B)).card ≤ 2 ^ (k + 3) := by
  let U1 := A.powerset
  let U2 := B.powerset
  let U3 := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S ⊆ A ∪ B ∧ (S ∩ A).card ≤ 1 ∧ (S ∩ B).card ≤ 1)
  have hsub : (Finset.univ : Finset (Finset (Fin n))).filter (ValidBlockNbr A B) ⊆
      U1 ∪ U2 ∪ U3 := by
    intro S hS
    obtain ⟨hSAB, hcase⟩ := (Finset.mem_filter.mp hS).2
    rcases hcase with hB0 | hA0 | h11
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_union.mp (hSAB hx) with hxA | hxB
      · exact hxA
      · have hmem : x ∈ S ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
        rw [hB0] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_union.mp (hSAB hx) with hxA | hxB
      · have hmem : x ∈ S ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
        rw [hA0] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
      · exact hxB
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSAB, h11⟩)
  have hU1 : U1.card = 2 ^ k := by rw [Finset.card_powerset, hAc]
  have hU2 : U2.card = 2 ^ k := by rw [Finset.card_powerset, hBc]
  have hU3 : U3.card ≤ (k + 1) * (k + 1) := by
    let PA := A.powerset.filter (fun T => T.card ≤ 1)
    let PB := B.powerset.filter (fun T => T.card ≤ 1)
    have hPA : PA.card = k + 1 := by
      have hdecomp : PA = {∅} ∪ A.image (fun x => ({x} : Finset (Fin n))) := by
        ext T
        simp only [PA, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hTA, hc⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨x, hTA (Finset.mem_singleton_self x), rfl⟩
        · rintro (rfl | ⟨x, hxA, rfl⟩)
          · exact ⟨Finset.empty_subset _, by simp⟩
          · exact ⟨Finset.singleton_subset_iff.mpr hxA, by simp⟩
      have hdisj : Disjoint ({∅} : Finset (Finset (Fin n))) (A.image (fun x => ({x} : Finset (Fin n)))) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        rw [Finset.mem_singleton] at h1; subst h1
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h2
        exact Finset.singleton_ne_empty x hx
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_image_of_injective _ Finset.singleton_injective, hAc]
      omega
    have hPB : PB.card = k + 1 := by
      have hdecomp : PB = {∅} ∪ B.image (fun x => ({x} : Finset (Fin n))) := by
        ext T
        simp only [PB, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hTB, hc⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨x, hTB (Finset.mem_singleton_self x), rfl⟩
        · rintro (rfl | ⟨x, hxB, rfl⟩)
          · exact ⟨Finset.empty_subset _, by simp⟩
          · exact ⟨Finset.singleton_subset_iff.mpr hxB, by simp⟩
      have hdisj : Disjoint ({∅} : Finset (Finset (Fin n))) (B.image (fun x => ({x} : Finset (Fin n)))) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        rw [Finset.mem_singleton] at h1; subst h1
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h2
        exact Finset.singleton_ne_empty x hx
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_image_of_injective _ Finset.singleton_injective, hBc]
      omega
    have hmap : U3 ⊆ (PA ×ˢ PB).image (fun p => p.1 ∪ p.2) := by
      intro S hS
      obtain ⟨hSAB, h1, h2⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_image.mpr ⟨(S ∩ A, S ∩ B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, h2⟩
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hSAB]
    calc U3.card
        ≤ ((PA ×ˢ PB).image (fun p => p.1 ∪ p.2)).card := Finset.card_le_card hmap
      _ ≤ (PA ×ˢ PB).card := Finset.card_image_le
      _ = (k + 1) * (k + 1) := by rw [Finset.card_product, hPA, hPB]
  have hsq := sq_succ_le_six_mul_pow k hk
  have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  calc ((Finset.univ : Finset (Finset (Fin n))).filter (ValidBlockNbr A B)).card
      ≤ (U1 ∪ U2 ∪ U3).card := Finset.card_le_card hsub
    _ ≤ (U1 ∪ U2).card + U3.card := Finset.card_union_le _ _
    _ ≤ U1.card + U2.card + U3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 ^ k + 2 ^ k + (k + 1) * (k + 1) := by rw [hU1, hU2]; exact Nat.add_le_add_left hU3 _
    _ ≤ 2 ^ (k + 3) := by omega

lemma pow_sub_le_descFactorial (d k : ℕ) : (d - k) ^ k ≤ d.descFactorial k := by
  induction k generalizing d with
  | zero => simp
  | succ m ih =>
    by_cases hdm : d ≤ m + 1
    · have hz : d - (m + 1) = 0 := by omega
      rw [hz, zero_pow (Nat.succ_ne_zero m)]
      exact Nat.zero_le _
    · rw [Nat.descFactorial_succ, pow_succ']
      have h1 : (d - (m + 1)) ^ m ≤ (d - m) ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : (d - m) ^ m ≤ d.descFactorial m := ih d
      have h3 : d - (m + 1) ≤ d - m := by omega
      exact Nat.mul_le_mul h3 (h1.trans h2)

lemma residue_sum_choose_le {n k : ℕ} (H : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hfree : ¬ HasKkk H k R) :
    (∑ v ∈ R, Nat.choose (R.filter (H.Adj v)).card k) ≤ k * Nat.choose R.card k := by
  let pairs := (R ×ˢ R.powersetCard k).filter (fun p => ∀ u ∈ p.2, H.Adj p.1 u)
  have hlhs : pairs.card = ∑ v ∈ R, Nat.choose (R.filter (H.Adj v)).card k := by
    have hfib : pairs = R.biUnion (fun v =>
        ((R.filter (H.Adj v)).powersetCard k).image (fun S => (v, S))) := by
      ext ⟨v, S⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hvR, hSR, hSc⟩, hadj⟩
        refine ⟨v, hvR, S, ⟨?_, hSc⟩, rfl⟩
        intro u huS
        exact Finset.mem_filter.mpr ⟨hSR huS, hadj u huS⟩
      · rintro ⟨v', hv'R, S', ⟨hS'sub, hS'c⟩, heq⟩
        have hv : v' = v := congrArg Prod.fst heq
        have hS : S' = S := congrArg Prod.snd heq
        subst hv; subst hS
        refine ⟨⟨hv'R, fun u hu => (Finset.mem_filter.mp (hS'sub hu)).1, hS'c⟩,
          fun u hu => (Finset.mem_filter.mp (hS'sub hu)).2⟩
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_powersetCard]
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.fst heq).symm
  have hrhs : pairs.card = ∑ S ∈ R.powersetCard k, (R.filter (fun v => ∀ u ∈ S, H.Adj v u)).card := by
    have hfib : pairs = (R.powersetCard k).biUnion (fun S =>
        (R.filter (fun v => ∀ u ∈ S, H.Adj v u)).image (fun v => (v, S))) := by
      ext ⟨v, S⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hvR, hS⟩, hadj⟩
        exact ⟨S, hS, v, ⟨hvR, hadj⟩, rfl⟩
      · rintro ⟨S', hS', v', ⟨hv'R, hv'adj⟩, heq⟩
        have hv : v' = v := congrArg Prod.fst heq
        have hS : S' = S := congrArg Prod.snd heq
        subst hv; subst hS
        exact ⟨⟨hv'R, hS'⟩, hv'adj⟩
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro S _
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    · intro S1 _ S2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.snd heq).symm
  have hcn_le : ∀ S ∈ R.powersetCard k, (R.filter (fun v => ∀ u ∈ S, H.Adj v u)).card ≤ k := by
    intro S hS
    by_contra hgt
    have hge : k ≤ (R.filter (fun v => ∀ u ∈ S, H.Adj v u)).card := by omega
    obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq hge
    have hAR : A ⊆ R := fun v hv => (Finset.mem_filter.mp (hAsub hv)).1
    have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hadj : ∀ a ∈ A, ∀ b ∈ S, H.Adj a b := fun a ha b hb =>
      (Finset.mem_filter.mp (hAsub ha)).2 b hb
    have hdisj : Disjoint A S := by
      rw [Finset.disjoint_left]
      intro v hvA hvS
      exact H.ne_of_adj (hadj v hvA v hvS) rfl
    exact hfree ⟨A, S, hAR, hSR, hAc, hSc, hdisj, hadj⟩
  rw [← hlhs, hrhs]
  calc ∑ S ∈ R.powersetCard k, (R.filter (fun v => ∀ u ∈ S, H.Adj v u)).card
      ≤ ∑ _S ∈ R.powersetCard k, k := Finset.sum_le_sum hcn_le
    _ = k * Nat.choose R.card k := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

lemma residue_sum_pow_le {n k : ℕ} (H : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hfree : ¬ HasKkk H k R) :
    (∑ v ∈ R, ((R.filter (H.Adj v)).card - k) ^ k) ≤ k * n ^ k := by
  have hch := residue_sum_choose_le H R hfree
  have h1 : (∑ v ∈ R, ((R.filter (H.Adj v)).card - k) ^ k) ≤
      ∑ v ∈ R, Nat.factorial k * Nat.choose (R.filter (H.Adj v)).card k := by
    apply Finset.sum_le_sum
    intro v _
    calc ((R.filter (H.Adj v)).card - k) ^ k
        ≤ (R.filter (H.Adj v)).card.descFactorial k := pow_sub_le_descFactorial _ k
      _ = Nat.factorial k * Nat.choose (R.filter (H.Adj v)).card k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hRle : R.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ R
  calc (∑ v ∈ R, ((R.filter (H.Adj v)).card - k) ^ k)
      ≤ ∑ v ∈ R, Nat.factorial k * Nat.choose (R.filter (H.Adj v)).card k := h1
    _ = Nat.factorial k * ∑ v ∈ R, Nat.choose (R.filter (H.Adj v)).card k := by
        rw [Finset.mul_sum]
    _ ≤ Nat.factorial k * (k * Nat.choose R.card k) := Nat.mul_le_mul_left _ hch
    _ = k * (Nat.factorial k * Nat.choose R.card k) := by ring
    _ = k * R.card.descFactorial k := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ k * R.card ^ k := Nat.mul_le_mul_left k (Nat.descFactorial_le_pow R.card k)
    _ ≤ k * n ^ k := Nat.mul_le_mul_left k (Nat.pow_le_pow_left hRle k)

end KkkPackingAndResidue

section Log2Arithmetic

lemma sixteen_mul_log2_succ_le (L : ℕ) (hL : 128 ≤ L) :
    16 * (1 + Nat.log2 L) ≤ L := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases h256 : L < 256
    · have hlog : Nat.log2 L = 7 := by
        have h1 : 7 ≤ Nat.log2 L := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
        have h2 : Nat.log2 L < 8 := (Nat.log2_lt (by omega)).mpr (by norm_num; omega)
        omega
      rw [hlog]; omega
    · have hhalf : 128 ≤ L / 2 := by omega
      have hlt : L / 2 < L := by omega
      have hih := ih (L / 2) hlt hhalf
      have hlog : Nat.log2 L = Nat.log2 (L / 2) + 1 := by
        rw [Nat.log2_eq_iff (by omega)]
        have h1 : 2 ^ Nat.log2 (L / 2) ≤ L / 2 := Nat.log2_self_le (by omega)
        have h2 : L / 2 < 2 ^ (Nat.log2 (L / 2) + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        constructor
        · rw [pow_succ']; omega
        · rw [pow_succ', pow_succ']; omega
      rw [hlog]; omega

lemma lt_two_pow_log2_succ (x : ℕ) (hx : 1 ≤ x) : x < 2 ^ (1 + Nat.log2 x) := by
  rw [Nat.add_comm]
  exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

lemma residue_edges_bound {n : ℕ} (H : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hL : 128 ≤ Nat.log2 n)
    (hfree : ¬ HasKkk H (Nat.log2 n / (8 * (1 + Nat.log2 (Nat.log2 n)))) R) :
    let L := Nat.log2 n
    let M := 1 + Nat.log2 L
    ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)).card ≤ 3 * n ^ 2 / 2 ^ (3 * M) := by
  intro L M
  set k := L / (8 * M)
  have h16M : 16 * M ≤ L := sixteen_mul_log2_succ_le L hL
  have hMpos : 1 ≤ M := by omega
  have h8Mk : 8 * M * k ≤ L := by
    have h := Nat.div_mul_le_self L (8 * M)
    change k * (8 * M) ≤ L at h
    linarith
  have hn_pos : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hL
  have h2L_le : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
  have hn_lt : n < 2 ^ (L + 1) := by
    have := lt_two_pow_log2_succ n hn_pos
    rwa [Nat.add_comm] at this
  have hL_lt : L < 2 ^ M := lt_two_pow_log2_succ L (by omega)
  have hk_lt : k < 2 ^ M := lt_of_le_of_lt (Nat.div_le_self L (8 * M)) hL_lt
  let T := 2 ^ (L - 3 * M)
  let deg : Fin n → ℕ := fun v => (R.filter (H.Adj v)).card
  let B := R.filter (fun v => k + T ≤ deg v)
  have hpow_sum := residue_sum_pow_le H R hfree
  have hB_pow : B.card * T ^ k ≤ k * n ^ k := by
    calc B.card * T ^ k
        = ∑ _v ∈ B, T ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, (deg v - k) ^ k := by
          apply Finset.sum_le_sum
          intro v hv
          have hge : k + T ≤ deg v := (Finset.mem_filter.mp hv).2
          exact Nat.pow_le_pow_left (by omega) k
      _ ≤ ∑ v ∈ R, (deg v - k) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ k * n ^ k := hpow_sum
  have hB_bound : B.card * 2 ^ (3 * M) ≤ n := by
    have hTk_pos : 0 < T ^ k := pow_pos (pow_pos (by norm_num) _) _
    have hexp_le : M + (3 * M + 1) * k + 3 * M ≤ L := by
      have h1 : (3 * M + 1) * k ≤ 4 * M * k := Nat.mul_le_mul_right k (by omega)
      have h2 : 4 * M * k + 4 * M * k = 8 * M * k := by ring
      omega
    have hmul : (B.card * 2 ^ (3 * M)) * T ^ k ≤ n * T ^ k := by
      calc (B.card * 2 ^ (3 * M)) * T ^ k
          = (B.card * T ^ k) * 2 ^ (3 * M) := by ring
        _ ≤ (k * n ^ k) * 2 ^ (3 * M) := Nat.mul_le_mul_right _ hB_pow
        _ ≤ (2 ^ M * (2 ^ (L + 1)) ^ k) * 2 ^ (3 * M) := by
            have h1 : k ≤ 2 ^ M := le_of_lt hk_lt
            have h2 : n ^ k ≤ (2 ^ (L + 1)) ^ k := Nat.pow_le_pow_left (le_of_lt hn_lt) k
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = 2 ^ (M + (L + 1) * k + 3 * M) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
        _ = 2 ^ (M + (3 * M + 1) * k + 3 * M) * 2 ^ ((L - 3 * M) * k) := by
            rw [← pow_add]
            congr 1
            have hsub : (3 * M + 1) * k + (L - 3 * M) * k = (L + 1) * k := by
              rw [← add_mul]
              congr 1; omega
            omega
        _ ≤ 2 ^ L * 2 ^ ((L - 3 * M) * k) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp_le)
        _ ≤ n * T ^ k := by
            dsimp [T]; rw [← pow_mul]
            exact Nat.mul_le_mul_right _ h2L_le
    exact Nat.le_of_mul_le_mul_right hmul hTk_pos
  have hsum_deg : ∑ v ∈ R, deg v = ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)).card := by
    have hfib : (R ×ˢ R).filter (fun p => H.Adj p.1 p.2) =
        R.biUnion (fun v => (R.filter (H.Adj v)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hv, hu⟩, hadj⟩
        exact ⟨v, hv, u, ⟨hu, hadj⟩, rfl⟩
      · rintro ⟨v', hv', u', ⟨hu', hadj⟩, heq⟩
        have h1 : v' = v := congrArg Prod.fst heq
        have h2 : u' = u := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨⟨hv', hu'⟩, hadj⟩
    rw [hfib, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.fst heq).symm
  have hRle : R.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ R
  have hsum_le : ∑ v ∈ R, deg v ≤ B.card * n + R.card * (k + T) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not R (fun v => k + T ≤ deg v) deg).symm
    rw [hsplit]
    apply Nat.add_le_add
    · calc ∑ v ∈ B, deg v
          ≤ ∑ _v ∈ B, n := by
            apply Finset.sum_le_sum; intro v _
            have h1 : (R.filter (H.Adj v)).card ≤ R.card := Finset.card_filter_le _ _
            exact h1.trans hRle
        _ = B.card * n := by rw [Finset.sum_const, smul_eq_mul]
    · calc ∑ v ∈ R.filter (fun v => ¬ k + T ≤ deg v), deg v
          ≤ ∑ _v ∈ R.filter (fun v => ¬ k + T ≤ deg v), (k + T) := by
            apply Finset.sum_le_sum; intro v hv
            have hlt := (Finset.mem_filter.mp hv).2; omega
        _ = (R.filter (fun v => ¬ k + T ≤ deg v)).card * (k + T) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ R.card * (k + T) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hk_term : n * k * 2 ^ (3 * M) ≤ n ^ 2 := by
    have h1 : k * 2 ^ (3 * M) ≤ n := by
      calc k * 2 ^ (3 * M)
          ≤ 2 ^ M * 2 ^ (3 * M) := Nat.mul_le_mul_right _ (le_of_lt hk_lt)
        _ = 2 ^ (4 * M) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := h2L_le
    calc n * k * 2 ^ (3 * M) = n * (k * 2 ^ (3 * M)) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h1
      _ = n ^ 2 := by ring
  have hT_term : n * T * 2 ^ (3 * M) ≤ n ^ 2 := by
    have h1 : T * 2 ^ (3 * M) = 2 ^ L := by
      dsimp [T]; rw [← pow_add]; congr 1; omega
    calc n * T * 2 ^ (3 * M) = n * (T * 2 ^ (3 * M)) := by ring
      _ = n * 2 ^ L := by rw [h1]
      _ ≤ n * n := Nat.mul_le_mul_left n h2L_le
      _ = n ^ 2 := by ring
  have hB_term : B.card * n * 2 ^ (3 * M) ≤ n ^ 2 := by
    calc B.card * n * 2 ^ (3 * M) = (B.card * 2 ^ (3 * M)) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hB_bound
      _ = n ^ 2 := by ring
  have htot : ((R ×ˢ R).filter (fun p => H.Adj p.1 p.2)).card * 2 ^ (3 * M) ≤ 3 * n ^ 2 := by
    rw [← hsum_deg]
    calc (∑ v ∈ R, deg v) * 2 ^ (3 * M)
        ≤ (B.card * n + R.card * (k + T)) * 2 ^ (3 * M) := Nat.mul_le_mul_right _ hsum_le
      _ ≤ (B.card * n + n * (k + T)) * 2 ^ (3 * M) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hRle) _)
      _ = B.card * n * 2 ^ (3 * M) + n * k * 2 ^ (3 * M) + n * T * 2 ^ (3 * M) := by ring
      _ ≤ n ^ 2 + n ^ 2 + n ^ 2 := Nat.add_le_add (Nat.add_le_add hB_term hk_term) hT_term
      _ = 3 * n ^ 2 := by ring
  exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) _)).mpr htot

end Log2Arithmetic

section DiamondFreeCounting

def lblA {n : ℕ} (lbl : Fin n → Fin (2 * n + 1)) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (lbl v).val = 2 * i + 1)

def lblB {n : ℕ} (lbl : Fin n → Fin (2 * n + 1)) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (lbl v).val = 2 * i + 2)

def lblR {n : ℕ} (lbl : Fin n → Fin (2 * n + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (lbl v).val = 0)

lemma mem_lblA {n : ℕ} {lbl : Fin n → Fin (2 * n + 1)} {i : ℕ} {v : Fin n} :
    v ∈ lblA lbl i ↔ (lbl v).val = 2 * i + 1 := by
  simp [lblA]

lemma mem_lblB {n : ℕ} {lbl : Fin n → Fin (2 * n + 1)} {i : ℕ} {v : Fin n} :
    v ∈ lblB lbl i ↔ (lbl v).val = 2 * i + 2 := by
  simp [lblB]

lemma mem_lblR {n : ℕ} {lbl : Fin n → Fin (2 * n + 1)} {v : Fin n} :
    v ∈ lblR lbl ↔ (lbl v).val = 0 := by
  simp [lblR]

def validLbl {n : ℕ} (k t : ℕ) (lbl : Fin n → Fin (2 * n + 1)) : Prop :=
  (∀ i : Fin t, (lblA lbl i.val).card = k ∧ (lblB lbl i.val).card = k) ∧
  (∀ v : Fin n, (lbl v).val ≤ 2 * t)

def activePairs {n : ℕ} (t : ℕ) (lbl : Fin n → Fin (2 * n + 1)) : Finset (Fin n × Fin t) :=
  Finset.univ.filter (fun p => (lbl p.1).val = 0 ∨ 2 * p.2.val + 2 < (lbl p.1).val)

lemma mem_activePairs {n t : ℕ} {lbl : Fin n → Fin (2 * n + 1)} {p : Fin n × Fin t} :
    p ∈ activePairs t lbl ↔ (lbl p.1).val = 0 ∨ 2 * p.2.val + 2 < (lbl p.1).val := by
  simp [activePairs]

lemma activePairs_card {n k t : ℕ} {lbl : Fin n → Fin (2 * n + 1)}
    (hvl : validLbl k t lbl) :
    4 * k * (activePairs t lbl).card ≤ n ^ 2 := by
  let r := (lblR lbl).card
  have hpart : ∀ v : Fin n, v ∈ lblR lbl ∨ ∃ i : Fin t, v ∈ lblA lbl i.val ∨ v ∈ lblB lbl i.val := by
    intro v
    have hle := hvl.2 v
    by_cases h0 : (lbl v).val = 0
    · exact Or.inl (mem_lblR.mpr h0)
    · right
      set idx := ((lbl v).val - 1) / 2
      have hidx : idx < t := by omega
      refine ⟨⟨idx, hidx⟩, ?_⟩
      by_cases hpar : (lbl v).val % 2 = 1
      · left; exact mem_lblA.mpr (by dsimp only [idx]; omega)
      · right; exact mem_lblB.mpr (by dsimp only [idx]; omega)
  have hdisj_AB : ∀ i j : Fin t, Disjoint (lblA lbl i.val) (lblB lbl j.val) := by
    intro i j; rw [Finset.disjoint_left]; intro v h1 h2
    have e1 := mem_lblA.mp h1
    have e2 := mem_lblB.mp h2
    omega
  have hdisj_AA : ∀ i j : Fin t, i ≠ j → Disjoint (lblA lbl i.val) (lblA lbl j.val) := by
    intro i j hij; rw [Finset.disjoint_left]; intro v h1 h2
    have e1 := mem_lblA.mp h1
    have e2 := mem_lblA.mp h2
    exact hij (Fin.ext (by omega))
  have hdisj_BB : ∀ i j : Fin t, i ≠ j → Disjoint (lblB lbl i.val) (lblB lbl j.val) := by
    intro i j hij; rw [Finset.disjoint_left]; intro v h1 h2
    have e1 := mem_lblB.mp h1
    have e2 := mem_lblB.mp h2
    exact hij (Fin.ext (by omega))
  have hdisj_R : ∀ i : Fin t, Disjoint (lblR lbl) (lblA lbl i.val ∪ lblB lbl i.val) := by
    intro i; rw [Finset.disjoint_left]; intro v h1 h2
    have e1 := mem_lblR.mp h1
    rcases Finset.mem_union.mp h2 with h | h
    · have e2 := mem_lblA.mp h; omega
    · have e2 := mem_lblB.mp h; omega
  have hsr : 2 * k * t + r = n := by
    let U := Finset.univ.biUnion (fun i : Fin t => lblA lbl i.val ∪ lblB lbl i.val)
    have hUcard : U.card = 2 * k * t := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ i : Fin t, (lblA lbl i.val ∪ lblB lbl i.val).card = 2 * k := by
          intro i
          rw [Finset.card_union_of_disjoint (hdisj_AB i i), (hvl.1 i).1, (hvl.1 i).2]; omega
        simp [hterm, mul_comm]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_union.mp h1 with ha1 | hb1 <;> rcases Finset.mem_union.mp h2 with ha2 | hb2
        · exact (Finset.disjoint_left.mp (hdisj_AA i j hij)) ha1 ha2
        · exact (Finset.disjoint_left.mp (hdisj_AB i j)) ha1 hb2
        · exact (Finset.disjoint_left.mp (hdisj_AB j i)) ha2 hb1
        · exact (Finset.disjoint_left.mp (hdisj_BB i j hij)) hb1 hb2
    have hdisj_RU : Disjoint (lblR lbl) U := by
      rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.disjoint_left.mp (hdisj_R i)) h1 hi
    have huniv : lblR lbl ∪ U = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart v with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union.mpr hi⟩)
    have hc : (lblR lbl ∪ U).card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj_RU, hUcard] at hc
    omega
  have hP_card : (activePairs t lbl).card = r * t + ∑ j : Fin t, 2 * k * j.val := by
    let P_R := lblR lbl ×ˢ (Finset.univ : Finset (Fin t))
    let P_B := Finset.univ.biUnion (fun j : Fin t =>
      (lblA lbl j.val ∪ lblB lbl j.val) ×ˢ (Finset.univ.filter (fun i : Fin t => i.val < j.val)))
    have hdecomp : activePairs t lbl = P_R ∪ P_B := by
      ext ⟨v, i⟩
      simp only [activePairs, P_R, P_B, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_union, Finset.mem_product, Finset.mem_biUnion, lblR, lblA, lblB]
      constructor
      · intro h
        rcases h with h0 | hgt
        · exact Or.inl h0
        · right
          rcases hpart v with hR | ⟨j, hj⟩
          · have e0 := mem_lblR.mp hR; omega
          · refine ⟨j, ?_, ?_⟩
            · rcases hj with hA | hB
              · exact Or.inl (mem_lblA.mp hA)
              · exact Or.inr (mem_lblB.mp hB)
            · rcases hj with hA | hB
              · have e := mem_lblA.mp hA; omega
              · have e := mem_lblB.mp hB; omega
      · rintro (h0 | ⟨j, hAB, hij⟩)
        · exact Or.inl h0
        · right; rcases hAB with hA | hB <;> omega
    have hdisj_PB : Disjoint P_R P_B := by
      rw [Finset.disjoint_left]; intro ⟨v, i⟩ h1 h2
      have hR : v ∈ lblR lbl := (Finset.mem_product.mp h1).1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.disjoint_left.mp (hdisj_R j)) hR (Finset.mem_product.mp hj).1
    rw [hdecomp, Finset.card_union_of_disjoint hdisj_PB]
    congr 1
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_product, Finset.card_union_of_disjoint (hdisj_AB j j),
          (hvl.1 j).1, (hvl.1 j).2]
        have hlt : (Finset.univ.filter (fun i : Fin t => i.val < j.val)).card = j.val := by
          have h1 : (Finset.univ.filter (fun i : Fin t => i.val < j.val)).card =
              (Finset.univ : Finset (Fin j.val)).card := by
            refine Finset.card_bij (fun (i : Fin t) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin j.val => z.val) h)) ?_
            intro a _
            exact ⟨⟨a.val, lt_trans a.isLt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩
          rw [h1, Finset.card_univ, Fintype.card_fin]
        rw [hlt]; ring
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨v, i⟩ h1 h2
        have v1 := (Finset.mem_product.mp h1).1
        have v2 := (Finset.mem_product.mp h2).1
        rcases Finset.mem_union.mp v1 with ha1 | hb1 <;> rcases Finset.mem_union.mp v2 with ha2 | hb2
        · exact (Finset.disjoint_left.mp (hdisj_AA j1 j2 hne)) ha1 ha2
        · exact (Finset.disjoint_left.mp (hdisj_AB j1 j2)) ha1 hb2
        · exact (Finset.disjoint_left.mp (hdisj_AB j2 j1)) ha2 hb1
        · exact (Finset.disjoint_left.mp (hdisj_BB j1 j2 hne)) hb1 hb2
  have hsum_j : 2 * ∑ j : Fin t, j.val ≤ t * t := by
    have h1 : ∑ j : Fin t, j.val = t * (t - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) t, Finset.sum_range_id]
    have h2 : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le _ 2
    have h3 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  have hsum_2kj : 2 * ∑ j : Fin t, 2 * k * j.val ≤ 2 * k * (t * t) := by
    rw [← Finset.mul_sum]
    calc 2 * (2 * k * ∑ j : Fin t, j.val)
        = k * (2 * (2 * ∑ j : Fin t, j.val)) := by ring
      _ ≤ k * (2 * (t * t)) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 hsum_j)
      _ = 2 * k * (t * t) := by ring
  rw [hP_card]
  have h4kP : 4 * k * (r * t + ∑ j : Fin t, 2 * k * j.val) ≤
      2 * (2 * k * t) * r + (2 * k * t) ^ 2 := by
    calc 4 * k * (r * t + ∑ j : Fin t, 2 * k * j.val)
        = 2 * (2 * k * t) * r + 2 * k * (2 * ∑ j : Fin t, 2 * k * j.val) := by ring
      _ ≤ 2 * (2 * k * t) * r + 2 * k * (2 * k * (t * t)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (2 * k) hsum_2kj) _
      _ = 2 * (2 * k * t) * r + (2 * k * t) ^ 2 := by ring
  calc 4 * k * (r * t + ∑ j : Fin t, 2 * k * j.val)
      ≤ 2 * (2 * k * t) * r + (2 * k * t) ^ 2 := h4kP
    _ ≤ (2 * k * t + r) ^ 2 := by nlinarith
    _ = n ^ 2 := by rw [hsr]

lemma subset_eq_image_fin {α : Type*} (S : Finset α) (m : ℕ) (hm : S.card ≤ m) :
    ∃ f : Fin m → Option α, Finset.univ.biUnion (fun i => (f i).toFinset) = S := by
  let L := S.toList
  have hlen : L.length ≤ m := by rw [Finset.length_toList]; exact hm
  refine ⟨fun i => L[i.val]?, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : x ∈ L := List.mem_of_getElem? hi
    exact Finset.mem_toList.mp hmem
  · intro hx
    have hmem : x ∈ L := Finset.mem_toList.mpr hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
    simp [hget, hidx]

lemma card_diamondFree_le (n : ℕ) (hL : 128 ≤ Nat.log2 n) :
    let L := Nat.log2 n
    let M := 1 + Nat.log2 L
    let df := (Finset.univ : Finset (SimpleGraph (Fin n))).filter DiamondFree
    df.card ^ (4 * L) ≤ 2 ^ (n ^ 2 * L + 200 * n ^ 2 * M) := by
  intro L M df
  set k := L / (8 * M)
  set E_lim := 3 * n ^ 2 / 2 ^ (3 * M)
  have h16M : 16 * M ≤ L := sixteen_mul_log2_succ_le L hL
  have hMpos : 1 ≤ M := by omega
  have hk2 : 2 ≤ k := by
    have : 2 * (8 * M) ≤ L := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have h8Mk : 8 * M * k ≤ L := by
    have h := Nat.div_mul_le_self L (8 * M)
    change k * (8 * M) ≤ L at h
    linarith
  have hL_le_16Mk : L ≤ 16 * M * k := by
    have h1 : L < (k + 1) * (8 * M) := by
      have h := Nat.lt_div_mul_add (a := L) (b := 8 * M) (by omega)
      change L < k * (8 * M) + 8 * M at h
      linarith
    have h2 : (k + 1) * (8 * M) ≤ 2 * k * (8 * M) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hn_pos : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hL
  have h2L_le : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
  have hn_lt : n < 2 ^ (L + 1) := by
    have := lt_two_pow_log2_succ n hn_pos; rwa [Nat.add_comm] at this
  have hL_lt : L < 2 ^ M := lt_two_pow_log2_succ L (by omega)
  let Outer := (Finset.univ : Finset (Fin (n + 1) × (Fin n → Fin (2 * n + 1)))).filter
    (fun q => validLbl k q.1.val q.2)
  let Fiber (q : Fin (n + 1) × (Fin n → Fin (2 * n + 1))) : Finset (SimpleGraph (Fin n)) :=
    df.filter (fun H =>
      (∀ i : Fin q.1.val, ∀ a ∈ lblA q.2 i.val, ∀ b ∈ lblB q.2 i.val, H.Adj a b) ∧
      ¬ HasKkk H k (lblR q.2))
  have hcover : df ⊆ Outer.biUnion Fiber := by
    intro H hH
    obtain ⟨t, ht_le, A, B, hp, hfree⟩ := exists_maximal_pack (by omega : 1 ≤ k) H
    let lbl : Fin n → Fin (2 * n + 1) := fun v =>
      if hA : ∃ i : Fin t, v ∈ A i then
        ⟨2 * (Classical.choose hA).val + 1, by have := (Classical.choose hA).isLt; omega⟩
      else if hB : ∃ i : Fin t, v ∈ B i then
        ⟨2 * (Classical.choose hB).val + 2, by have := (Classical.choose hB).isLt; omega⟩
      else ⟨0, by omega⟩
    have hA_eq : ∀ i : Fin t, lblA lbl i.val = A i := by
      intro i
      ext v
      rw [mem_lblA]
      constructor
      · intro hv
        dsimp [lbl] at hv
        by_cases hA : ∃ j : Fin t, v ∈ A j
        · rw [dite_eq_left hA] at hv
          dsimp only at hv
          have heq : Classical.choose hA = i := Fin.ext (by omega)
          rw [← heq]; exact Classical.choose_spec hA
        · rw [dite_eq_right hA] at hv
          by_cases hB : ∃ j : Fin t, v ∈ B j
          · rw [dite_eq_left hB] at hv; dsimp only at hv; omega
          · rw [dite_eq_right hB] at hv; simp at hv
      · intro hvA
        have hA : ∃ j : Fin t, v ∈ A j := ⟨i, hvA⟩
        dsimp [lbl]
        rw [dite_eq_left hA]
        dsimp only
        have hch : Classical.choose hA = i := by
          by_contra hne
          have h1 : v ∈ A (Classical.choose hA) ∪ B (Classical.choose hA) :=
            Finset.mem_union_left _ (Classical.choose_spec hA)
          have h2 : v ∈ A i ∪ B i := Finset.mem_union_left _ hvA
          exact (Finset.disjoint_left.mp (hp.2.2.1 _ _ hne)) h1 h2
        rw [hch]
    have hB_eq : ∀ i : Fin t, lblB lbl i.val = B i := by
      intro i
      ext v
      rw [mem_lblB]
      constructor
      · intro hv
        dsimp [lbl] at hv
        by_cases hA : ∃ j : Fin t, v ∈ A j
        · rw [dite_eq_left hA] at hv; dsimp only at hv; omega
        · rw [dite_eq_right hA] at hv
          by_cases hB : ∃ j : Fin t, v ∈ B j
          · rw [dite_eq_left hB] at hv
            dsimp only at hv
            have heq : Classical.choose hB = i := Fin.ext (by omega)
            rw [← heq]; exact Classical.choose_spec hB
          · rw [dite_eq_right hB] at hv; simp at hv
      · intro hvB
        have hnotA : ¬ ∃ j : Fin t, v ∈ A j := by
          rintro ⟨j, hvA⟩
          by_cases hji : j = i
          · subst hji; exact (Finset.disjoint_left.mp (hp.2.1 j)) hvA hvB
          · exact (Finset.disjoint_left.mp (hp.2.2.1 j i hji))
              (Finset.mem_union_left _ hvA) (Finset.mem_union_right _ hvB)
        have hB : ∃ j : Fin t, v ∈ B j := ⟨i, hvB⟩
        dsimp [lbl]
        rw [dite_eq_right hnotA, dite_eq_left hB]
        dsimp only
        have hch : Classical.choose hB = i := by
          by_contra hne
          have h1 : v ∈ A (Classical.choose hB) ∪ B (Classical.choose hB) :=
            Finset.mem_union_right _ (Classical.choose_spec hB)
          have h2 : v ∈ A i ∪ B i := Finset.mem_union_right _ hvB
          exact (Finset.disjoint_left.mp (hp.2.2.1 _ _ hne)) h1 h2
        rw [hch]
    have hR_eq : lblR lbl = Finset.univ \ Finset.univ.biUnion (fun i : Fin t => A i ∪ B i) := by
      ext v
      rw [mem_lblR, Finset.mem_sdiff]
      simp only [Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_union]
      dsimp [lbl]
      by_cases hA : ∃ i : Fin t, v ∈ A i
      · rw [dite_eq_left hA]
        constructor
        · intro h; dsimp only at h; omega
        · intro h; obtain ⟨i, hi⟩ := hA; exact False.elim (h ⟨i, Or.inl hi⟩)
      · rw [dite_eq_right hA]
        by_cases hB : ∃ i : Fin t, v ∈ B i
        · rw [dite_eq_left hB]
          constructor
          · intro h; dsimp only at h; omega
          · intro h; obtain ⟨i, hi⟩ := hB; exact False.elim (h ⟨i, Or.inr hi⟩)
        · rw [dite_eq_right hB]
          constructor
          · intro _; rintro ⟨i, hi | hi⟩
            · exact hA ⟨i, hi⟩
            · exact hB ⟨i, hi⟩
          · intro _; rfl
    have hvl : validLbl k t lbl := by
      refine ⟨fun i => ?_, fun v => ?_⟩
      · rw [hA_eq i, hB_eq i]; exact hp.1 i
      · dsimp [lbl]
        split_ifs with hA hB
        · dsimp only; have := (Classical.choose hA).isLt; omega
        · dsimp only; have := (Classical.choose hB).isLt; omega
        · simp
    rw [Finset.mem_biUnion]
    refine ⟨(⟨t, Nat.lt_succ_of_le ht_le⟩, lbl),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩,
      Finset.mem_filter.mpr ⟨hH, ?_, ?_⟩⟩
    · intro i a ha b hb
      rw [hA_eq i] at ha; rw [hB_eq i] at hb
      exact hp.2.2.2 i a ha b hb
    · rw [hR_eq]; exact hfree
  have hfiber_bound : ∀ q ∈ Outer,
      (Fiber q).card ≤ 2 ^ ((k + 3) * (activePairs q.1.val q.2).card) * (n ^ 2 + 1) ^ E_lim := by
    intro q hq
    rcases q with ⟨⟨t, ht⟩, lbl⟩
    have hvl : validLbl k t lbl := (Finset.mem_filter.mp hq).2
    let AP := activePairs t lbl
    let NbrSpace := Fintype.piFinset (fun p : AP =>
      (Finset.univ : Finset (Finset (Fin n))).filter (ValidBlockNbr (lblA lbl p.1.2.val) (lblB lbl p.1.2.val)))
    let ResSpace := (Finset.univ : Finset (Fin E_lim → Option (Fin n × Fin n)))
    let decodeG (nbr : AP → Finset (Fin n)) (res : Fin E_lim → Option (Fin n × Fin n)) :
        SimpleGraph (Fin n) :=
      let resSet := Finset.univ.biUnion (fun e : Fin E_lim => (res e).toFinset)
      let rawAdj (u v : Fin n) : Prop :=
        (u ∈ lblR lbl ∧ v ∈ lblR lbl ∧ (u, v) ∈ resSet) ∨
        (∃ i : Fin t, (u ∈ lblA lbl i.val ∧ v ∈ lblB lbl i.val) ∨ (u ∈ lblB lbl i.val ∧ v ∈ lblA lbl i.val)) ∨
        (∃ (p : AP), (p.1.1 = u ∧ v ∈ nbr p) ∨ (p.1.1 = v ∧ u ∈ nbr p))
      SimpleGraph.fromRel rawAdj
    have hsub_fib : Fiber (⟨t, ht⟩, lbl) ⊆ (NbrSpace ×ˢ ResSpace).image (fun z => decodeG z.1 z.2) := by
      intro H hH
      have hHdf : DiamondFree H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      have hHblocks := (Finset.mem_filter.mp hH).2.1
      have hHfree := (Finset.mem_filter.mp hH).2.2
      let nbr : AP → Finset (Fin n) := fun p =>
        (lblA lbl p.1.2.val ∪ lblB lbl p.1.2.val).filter (H.Adj p.1.1)
      have hnbr_mem : nbr ∈ NbrSpace := by
        rw [Fintype.mem_piFinset]
        intro p
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          diamondFree_nbr_valid hHdf (hHblocks p.1.2) p.1.1⟩
      have hres_card : ((lblR lbl ×ˢ lblR lbl).filter (fun p => H.Adj p.1 p.2)).card ≤ E_lim :=
        residue_edges_bound H (lblR lbl) hL hHfree
      obtain ⟨res, hres_eq⟩ := subset_eq_image_fin
        ((lblR lbl ×ˢ lblR lbl).filter (fun p => H.Adj p.1 p.2)) E_lim hres_card
      have hmem_res : ∀ p : Fin n × Fin n,
          p ∈ (Finset.univ.biUnion fun e => (res e).toFinset) ↔
          p ∈ (lblR lbl ×ˢ lblR lbl).filter (fun p => H.Adj p.1 p.2) := by
        intro p
        rw [← hres_eq]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine Finset.mem_image.mpr ⟨(nbr, res), Finset.mem_product.mpr ⟨hnbr_mem, Finset.mem_univ _⟩, ?_⟩
      ext u v
      simp only [decodeG, SimpleGraph.fromRel_adj, hmem_res]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · rcases h1 with ⟨_, _, hres⟩ | ⟨i, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ | ⟨p, ⟨rfl, hvn⟩ | ⟨rfl, hun⟩⟩
          · exact (Finset.mem_filter.mp hres).2
          · exact hHblocks i u ha v hb
          · exact (hHblocks i v ha u hb).symm
          · exact (Finset.mem_filter.mp hvn).2
          · exact (Finset.mem_filter.mp hun).2.symm
        · rcases h2 with ⟨_, _, hres⟩ | ⟨i, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ | ⟨p, ⟨rfl, hvn⟩ | ⟨rfl, hun⟩⟩
          · exact (Finset.mem_filter.mp hres).2.symm
          · exact (hHblocks i v ha u hb).symm
          · exact hHblocks i u ha v hb
          · exact (Finset.mem_filter.mp hvn).2.symm
          · exact (Finset.mem_filter.mp hun).2
      · intro hadj
        refine ⟨H.ne_of_adj hadj, Or.inl ?_⟩
        have hu_le := hvl.2 u
        have hv_le := hvl.2 v
        by_cases hu0 : (lbl u).val = 0 <;> by_cases hv0 : (lbl v).val = 0
        · left
          have huR : u ∈ lblR lbl := mem_lblR.mpr hu0
          have hvR : v ∈ lblR lbl := mem_lblR.mpr hv0
          exact ⟨huR, hvR, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huR, hvR⟩, hadj⟩⟩
        · right; right
          set j := ((lbl v).val - 1) / 2
          have hj : j < t := by omega
          have hp_mem : (u, (⟨j, hj⟩ : Fin t)) ∈ AP := mem_activePairs.mpr (Or.inl hu0)
          refine ⟨⟨(u, ⟨j, hj⟩), hp_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          refine Finset.mem_filter.mpr ⟨?_, hadj⟩
          by_cases hpar : (lbl v).val % 2 = 1
          · exact Finset.mem_union_left _ (mem_lblA.mpr (by dsimp only [j]; omega))
          · exact Finset.mem_union_right _ (mem_lblB.mpr (by dsimp only [j]; omega))
        · right; right
          set i := ((lbl u).val - 1) / 2
          have hi : i < t := by omega
          have hp_mem : (v, (⟨i, hi⟩ : Fin t)) ∈ AP := mem_activePairs.mpr (Or.inl hv0)
          refine ⟨⟨(v, ⟨i, hi⟩), hp_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          refine Finset.mem_filter.mpr ⟨?_, hadj.symm⟩
          by_cases hpar : (lbl u).val % 2 = 1
          · exact Finset.mem_union_left _ (mem_lblA.mpr (by dsimp only [i]; omega))
          · exact Finset.mem_union_right _ (mem_lblB.mpr (by dsimp only [i]; omega))
        · set i := ((lbl u).val - 1) / 2
          set j := ((lbl v).val - 1) / 2
          have hi : i < t := by omega
          have hj : j < t := by omega
          by_cases hij : i = j
          · right; left
            refine ⟨⟨i, hi⟩, ?_⟩
            by_cases hpu : (lbl u).val % 2 = 1 <;> by_cases hpv : (lbl v).val % 2 = 1
            · have huA : u ∈ lblA lbl i := mem_lblA.mpr (by dsimp only [i]; omega)
              have hvA : v ∈ lblA lbl i := mem_lblA.mpr (by dsimp only [i] at hij ⊢; omega)
              exact False.elim (diamondFree_indep_shore hHdf hk2 (hvl.1 ⟨i, hi⟩).2 (hHblocks ⟨i, hi⟩) huA hvA hadj)
            · exact Or.inl ⟨mem_lblA.mpr (by dsimp only [i]; omega),
                mem_lblB.mpr (by dsimp only [i] at hij ⊢; omega)⟩
            · exact Or.inr ⟨mem_lblB.mpr (by dsimp only [i]; omega),
                mem_lblA.mpr (by dsimp only [i] at hij ⊢; omega)⟩
            · have huB : u ∈ lblB lbl i := mem_lblB.mpr (by dsimp only [i]; omega)
              have hvB : v ∈ lblB lbl i := mem_lblB.mpr (by dsimp only [i] at hij ⊢; omega)
              exact False.elim (diamondFree_indep_shore hHdf hk2 (hvl.1 ⟨i, hi⟩).1
                (fun b hb a ha => (hHblocks ⟨i, hi⟩ a ha b hb).symm) huB hvB hadj)
          · right; right
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hp_mem : (v, (⟨i, hi⟩ : Fin t)) ∈ AP :=
                mem_activePairs.mpr (Or.inr (by dsimp only [i, j] at hlt ⊢; omega))
              refine ⟨⟨(v, ⟨i, hi⟩), hp_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
              refine Finset.mem_filter.mpr ⟨?_, hadj.symm⟩
              by_cases hpu : (lbl u).val % 2 = 1
              · exact Finset.mem_union_left _ (mem_lblA.mpr (by dsimp only [i]; omega))
              · exact Finset.mem_union_right _ (mem_lblB.mpr (by dsimp only [i]; omega))
            · have hp_mem : (u, (⟨j, hj⟩ : Fin t)) ∈ AP :=
                mem_activePairs.mpr (Or.inr (by dsimp only [i, j] at hgt ⊢; omega))
              refine ⟨⟨(u, ⟨j, hj⟩), hp_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
              refine Finset.mem_filter.mpr ⟨?_, hadj⟩
              by_cases hpv : (lbl v).val % 2 = 1
              · exact Finset.mem_union_left _ (mem_lblA.mpr (by dsimp only [j]; omega))
              · exact Finset.mem_union_right _ (mem_lblB.mpr (by dsimp only [j]; omega))
    have hNbr_le : NbrSpace.card ≤ 2 ^ ((k + 3) * AP.card) := by
      dsimp [NbrSpace]
      rw [Fintype.card_piFinset]
      calc ∏ p : AP, ((Finset.univ : Finset (Finset (Fin n))).filter
              (ValidBlockNbr (lblA lbl p.1.2.val) (lblB lbl p.1.2.val))).card
          ≤ ∏ _p : AP, 2 ^ (k + 3) := by
            refine Finset.prod_le_prod fun p _ => ?_
            exact card_validBlockNbr_le (by omega) (hvl.1 p.1.2).1 (hvl.1 p.1.2).2
        _ = (2 ^ (k + 3)) ^ AP.card := by simp
        _ = 2 ^ ((k + 3) * AP.card) := by rw [← pow_mul]
    have hRes_eq : ResSpace.card = (n ^ 2 + 1) ^ E_lim := by
      dsimp [ResSpace]
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      ring
    calc (Fiber (⟨t, ht⟩, lbl)).card
        ≤ ((NbrSpace ×ˢ ResSpace).image (fun z => decodeG z.1 z.2)).card := Finset.card_le_card hsub_fib
      _ ≤ (NbrSpace ×ˢ ResSpace).card := Finset.card_image_le
      _ = NbrSpace.card * ResSpace.card := Finset.card_product _ _
      _ ≤ 2 ^ ((k + 3) * AP.card) * (n ^ 2 + 1) ^ E_lim := by
          rw [hRes_eq]; exact Nat.mul_le_mul_right _ hNbr_le
  have hfiber_pow : ∀ q ∈ Outer,
      (Fiber q).card ^ (4 * L) ≤ 2 ^ (n ^ 2 * L + 100 * n ^ 2 * M) := by
    intro q hq
    have hvl : validLbl k q.1.val q.2 := (Finset.mem_filter.mp hq).2
    have h4kP : 4 * k * (activePairs q.1.val q.2).card ≤ n ^ 2 := activePairs_card hvl
    have hfib := hfiber_bound q hq
    have h4L_kP : 4 * L * (k * (activePairs q.1.val q.2).card) ≤ n ^ 2 * L := by
      calc 4 * L * (k * (activePairs q.1.val q.2).card)
          = (4 * k * (activePairs q.1.val q.2).card) * L := by ring
        _ ≤ n ^ 2 * L := Nat.mul_le_mul_right L h4kP
    have h4L_3P : 4 * L * (3 * (activePairs q.1.val q.2).card) ≤ 48 * n ^ 2 * M := by
      have hmul : k * (4 * L * (3 * (activePairs q.1.val q.2).card)) ≤ k * (48 * n ^ 2 * M) := by
        calc k * (4 * L * (3 * (activePairs q.1.val q.2).card))
            = 3 * L * (4 * k * (activePairs q.1.val q.2).card) := by ring
          _ ≤ 3 * L * n ^ 2 := Nat.mul_le_mul_left _ h4kP
          _ ≤ 3 * (16 * M * k) * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hL_le_16Mk)
          _ = k * (48 * n ^ 2 * M) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hn2_le : n ^ 2 + 1 ≤ 2 ^ (2 * L + 3) := by
      have h1 : n ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hn_lt) 2
      have h2 : (2 ^ (L + 1)) ^ 2 = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
      have h3 : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by rw [pow_succ']
      have h4 : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hE_bound : 4 * L * ((2 * L + 3) * E_lim) ≤ 48 * n ^ 2 := by
      have h1 : E_lim * 2 ^ (3 * M) ≤ 3 * n ^ 2 := Nat.div_mul_le_self _ _
      have h2 : 4 * L * (2 * L + 3) ≤ 16 * 2 ^ (3 * M) := by
        have h2L3 : 2 * L + 3 ≤ 3 * 2 ^ M := by omega
        have h4L : 4 * L ≤ 4 * 2 ^ M := by omega
        have hM1 : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by norm_num)
        calc 4 * L * (2 * L + 3)
            ≤ (4 * 2 ^ M) * (3 * 2 ^ M) := Nat.mul_le_mul h4L h2L3
          _ = 12 * (2 ^ M * 2 ^ M * 1) := by ring
          _ ≤ 16 * (2 ^ M * 2 ^ M * 2 ^ M) := by nlinarith
          _ = 16 * 2 ^ (3 * M) := by
              rw [← pow_add, ← pow_add]; congr 2; omega
      calc 4 * L * ((2 * L + 3) * E_lim)
          = (4 * L * (2 * L + 3)) * E_lim := by ring
        _ ≤ (16 * 2 ^ (3 * M)) * E_lim := Nat.mul_le_mul_right E_lim h2
        _ = 16 * (E_lim * 2 ^ (3 * M)) := by ring
        _ ≤ 16 * (3 * n ^ 2) := Nat.mul_le_mul_left 16 h1
        _ = 48 * n ^ 2 := by ring
    calc (Fiber q).card ^ (4 * L)
        ≤ (2 ^ ((k + 3) * (activePairs q.1.val q.2).card) * (n ^ 2 + 1) ^ E_lim) ^ (4 * L) :=
          Nat.pow_le_pow_left hfib _
      _ ≤ (2 ^ ((k + 3) * (activePairs q.1.val q.2).card) * (2 ^ (2 * L + 3)) ^ E_lim) ^ (4 * L) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2_le _)) _
      _ = 2 ^ (4 * L * (k * (activePairs q.1.val q.2).card) +
               4 * L * (3 * (activePairs q.1.val q.2).card) +
               4 * L * ((2 * L + 3) * E_lim)) := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          congr 1; ring
      _ ≤ 2 ^ (n ^ 2 * L + 100 * n ^ 2 * M) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have h48M : 48 * n ^ 2 ≤ 48 * n ^ 2 * M := Nat.le_mul_of_pos_right _ hMpos
          have h96 : 48 * n ^ 2 * M + 48 * n ^ 2 * M ≤ 100 * n ^ 2 * M := by nlinarith
          omega
  have hOuter_pow : Outer.card ^ (4 * L) ≤ 2 ^ (100 * n ^ 2 * M) := by
    have hO_le : Outer.card ≤ (n + 1) * (2 * n + 1) ^ n := by
      have h1 : Outer.card ≤ (Finset.univ : Finset (Fin (n + 1) × (Fin n → Fin (2 * n + 1)))).card :=
        Finset.card_filter_le _ _
      simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h1
    have h2n1 : 2 * n + 1 ≤ 2 ^ (L + 3) := by
      have h1 : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by rw [pow_succ', pow_succ']; ring
      omega
    have hn1 : n + 1 ≤ 2 ^ (L + 2) := by
      have h1 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ']
      omega
    have hL2_le_n : L * L ≤ n := by
      calc L * L ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul (le_of_lt hL_lt) (le_of_lt hL_lt)
        _ = 2 ^ (2 * M) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := h2L_le
    have hO_2 : Outer.card ≤ 2 ^ (n * (L + 4)) := by
      calc Outer.card
          ≤ (n + 1) * (2 * n + 1) ^ n := hO_le
        _ ≤ 2 ^ (L + 2) * (2 ^ (L + 3)) ^ n := Nat.mul_le_mul hn1 (Nat.pow_le_pow_left h2n1 n)
        _ = 2 ^ (L + 2 + (L + 3) * n) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (n * (L + 4)) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have : L + 2 ≤ n := by nlinarith
            nlinarith
    calc Outer.card ^ (4 * L)
        ≤ (2 ^ (n * (L + 4))) ^ (4 * L) := Nat.pow_le_pow_left hO_2 _
      _ = 2 ^ (4 * L * (L + 4) * n) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (100 * n ^ 2 * M) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have h1 : 4 * L * (L + 4) ≤ 8 * (L * L) := by nlinarith
          have h2 : 8 * (L * L) * n ≤ 8 * n ^ 2 := by
            calc 8 * (L * L) * n ≤ 8 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 8 hL2_le_n)
              _ = 8 * n ^ 2 := by ring
          have h3 : 8 * n ^ 2 ≤ 100 * n ^ 2 * M := by nlinarith
          nlinarith
  have hdf_le : df.card ≤ ∑ q ∈ Outer, (Fiber q).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  by_cases hO_empty : Outer.card = 0
  · have hO0 : Outer = ∅ := Finset.card_eq_zero.mp hO_empty
    rw [hO0, Finset.sum_empty] at hdf_le
    have hdf0 : df.card = 0 := Nat.eq_zero_of_le_zero hdf_le
    rw [hdf0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hmax : ∃ q0 ∈ Outer, ∀ q ∈ Outer, (Fiber q).card ≤ (Fiber q0).card :=
      Finset.exists_max_image Outer (fun q => (Fiber q).card) (Finset.card_pos.mp (by omega))
    obtain ⟨q0, hq0, hq0_max⟩ := hmax
    have hdf_mul : df.card ≤ Outer.card * (Fiber q0).card := by
      calc df.card ≤ ∑ q ∈ Outer, (Fiber q).card := hdf_le
        _ ≤ ∑ _q ∈ Outer, (Fiber q0).card := Finset.sum_le_sum hq0_max
        _ = Outer.card * (Fiber q0).card := by rw [Finset.sum_const, smul_eq_mul]
    calc df.card ^ (4 * L)
        ≤ (Outer.card * (Fiber q0).card) ^ (4 * L) := Nat.pow_le_pow_left hdf_mul _
      _ = Outer.card ^ (4 * L) * (Fiber q0).card ^ (4 * L) := mul_pow _ _ _
      _ ≤ 2 ^ (100 * n ^ 2 * M) * 2 ^ (n ^ 2 * L + 100 * n ^ 2 * M) :=
          Nat.mul_le_mul hOuter_pow (hfiber_pow q0 hq0)
      _ = 2 ^ (n ^ 2 * L + 200 * n ^ 2 * M) := by rw [← pow_add]; congr 1; ring

lemma upper_bound_all (n : ℕ) (hn : 4 ≤ n) :
    let L := Nat.log2 n
    (count3 n) ^ (4 * L) ≤ 2 ^ (n ^ 2 * L + 512 * n ^ 2 * (1 + Nat.log2 L)) := by
  intro L
  have hLpos : 1 ≤ L := by
    have : 2 ≤ L := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    omega
  by_cases hL128 : L < 128
  · let gs := (Finset.univ : Finset (SimpleGraph (Fin n)))
    have hgs_card : gs.card ≤ 2 ^ (n ^ 2) := by
      have hsub : gs ⊆ (Finset.univ : Finset (Finset (Fin n × Fin n))).image
          (fun S => SimpleGraph.fromRel (fun u v => (u, v) ∈ S)) := by
        intro G _
        refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2),
          Finset.mem_univ _, ?_⟩
        ext u v
        simp only [SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h | h⟩
          · exact h
          · exact h.symm
        · intro h; exact ⟨G.ne_of_adj h, Or.inl h⟩
      calc gs.card
          ≤ ((Finset.univ : Finset (Finset (Fin n × Fin n))).image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Finset (Fin n × Fin n))).card := Finset.card_image_le
        _ = 2 ^ (n ^ 2) := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]; ring
    have hcnt : count3 n ≤ 2 ^ (n ^ 2) := Finset.card_image_le.trans hgs_card
    calc (count3 n) ^ (4 * L)
        ≤ (2 ^ (n ^ 2)) ^ (4 * L) := Nat.pow_le_pow_left hcnt _
      _ = 2 ^ (4 * L * n ^ 2) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (n ^ 2 * L + 512 * n ^ 2 * (1 + Nat.log2 L)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have hM : 1 ≤ 1 + Nat.log2 L := by omega
          nlinarith
  · push Not at hL128
    set M := 1 + Nat.log2 L
    set df := (Finset.univ : Finset (SimpleGraph (Fin n))).filter DiamondFree
    have hred : count3 n ≤ 1 + n ^ n * df.card := count_le_one_add_diamondFree n
    have hdf_pos : 1 ≤ df.card := by
      refine Finset.card_pos.mpr ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro x y z1 z2 hxy; exact False.elim hxy
    have hnn_pos : 1 ≤ n ^ n := Nat.one_le_pow _ _ (by omega)
    have hcnt_le : count3 n ≤ 2 * (n ^ n * df.card) := by
      have : 1 ≤ n ^ n * df.card := by nlinarith
      omega
    have h16M : 16 * M ≤ L := sixteen_mul_log2_succ_le L hL128
    have hMpos : 1 ≤ M := by omega
    have h2L_le : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
    have hn_lt : n < 2 ^ (L + 1) := by
      have := lt_two_pow_log2_succ n (by omega); rwa [Nat.add_comm] at this
    have hL_lt : L < 2 ^ M := lt_two_pow_log2_succ L (by omega)
    have hL2_le_n : L * L ≤ n := by
      calc L * L ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul (le_of_lt hL_lt) (le_of_lt hL_lt)
        _ = 2 ^ (2 * M) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := h2L_le
    have h2nn_pow : (2 * n ^ n) ^ (4 * L) ≤ 2 ^ (16 * n ^ 2 * M) := by
      have h1 : 2 * n ^ n ≤ 2 ^ (1 + n * (L + 1)) := by
        calc 2 * n ^ n
            ≤ 2 * (2 ^ (L + 1)) ^ n := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (le_of_lt hn_lt) n)
          _ = 2 ^ (1 + n * (L + 1)) := by rw [← pow_mul, pow_add, pow_one, mul_comm (L + 1) n]
      calc (2 * n ^ n) ^ (4 * L)
          ≤ (2 ^ (1 + n * (L + 1))) ^ (4 * L) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (4 * L + 4 * L * (L + 1) * n) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (16 * n ^ 2 * M) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have h2 : 4 * L * (L + 1) ≤ 8 * (L * L) := by nlinarith
            have h3 : 8 * (L * L) * n ≤ 8 * n ^ 2 := by
              calc 8 * (L * L) * n ≤ 8 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 8 hL2_le_n)
                _ = 8 * n ^ 2 := by ring
            have h4 : 4 * L ≤ 4 * n ^ 2 := by nlinarith
            nlinarith
    have hdf_pow := card_diamondFree_le n hL128
    calc (count3 n) ^ (4 * L)
        ≤ (2 * n ^ n * df.card) ^ (4 * L) := by
          have : 2 * (n ^ n * df.card) = 2 * n ^ n * df.card := by ring
          rw [this] at hcnt_le
          exact Nat.pow_le_pow_left hcnt_le _
      _ = (2 * n ^ n) ^ (4 * L) * df.card ^ (4 * L) := mul_pow _ _ _
      _ ≤ 2 ^ (16 * n ^ 2 * M) * 2 ^ (n ^ 2 * L + 200 * n ^ 2 * M) :=
          Nat.mul_le_mul h2nn_pow hdf_pow
      _ = 2 ^ (n ^ 2 * L + 216 * n ^ 2 * M) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (n ^ 2 * L + 512 * n ^ 2 * M) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith

end DiamondFreeCounting

end PEqualNP.Outside.L_lib_3114

theorem PEqualNP.Outside.L_lib_3114 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let count := fun (n : Nat) =>
  let V := Fin n
  let gs := (Finset.univ : Finset (SimpleGraph V))
  let ok := fun (G : SimpleGraph V) => ∃ f : V → Fin 3,
    ∀ u v, G.Adj u v → f u ≠ f v
  (gs.image (fun G => gs.filter (fun J => ok (G ⊔ J)))).card
(∀ n : Nat, 4 ≤ n → 2 ^ ((n/2)*(n-n/2)) ≤ count n) ∧
(∃ C : Nat, ∀ n : Nat, 4 ≤ n →
  let L := Nat.log2 n
  (count n)^(4*L) ≤ 2^(n^2*L + C*n^2*(1+Nat.log2 L))) := by
  refine ⟨fun n hn => ?_, 512, fun n hn => ?_⟩
  · have h := PEqualNP.Outside.L_lib_3114.lower_bound n hn
    dsimp only [PEqualNP.Outside.L_lib_3114.count3] at h
    dsimp only
    convert h using 8
    rfl
  · have h := PEqualNP.Outside.L_lib_3114.upper_bound_all n hn
    dsimp only [PEqualNP.Outside.L_lib_3114.count3] at h
    dsimp only
    convert h using 8
    rfl
