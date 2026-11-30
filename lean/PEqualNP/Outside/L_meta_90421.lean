import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90421

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fullMask : Nat := 0xffffffffffffffff
abbrev Masked (mask w : Nat) : Prop := w &&& mask = w
def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c
theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl
theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp
theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]
theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp
theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all
theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all
def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)
theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]
theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]
theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]
theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩
theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]
theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w
theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]
theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne
theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]
def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))
theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _
theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩
theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]
theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h
theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1
def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank
def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b
def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs
def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length
theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)
theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩
theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)
theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2
def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S
theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega
inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S
theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega
theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1
theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩
theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))
def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w
theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl
def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k
theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]
def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws
theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢
theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha
theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq
def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)
theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]
theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega
theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit
def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws
theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]
def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w
theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]
def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l
def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws
def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed
def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1
def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l
theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]
theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩
def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l
theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩
theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2
theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]
def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits
theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)
theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)
theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩
def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])
def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)
theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)
def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i
theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2
def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi
theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2
theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2
theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]
theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega
def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length
def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k
def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0
theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide
theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]
theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]
def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]
theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)
theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)
theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])
theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel
theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim
def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l
theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]
def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l
theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]
def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i
theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl
def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1
theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]
def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)
theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl
def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)
theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl
def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws
theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl
def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l
theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl
def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop
theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl
def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits
theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl
def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)
theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl
def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i
theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl
def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i
theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)
def forceWP {α : Type} (w : Nat) (k : Nat → α) : α :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)
theorem forceWP_eq {α : Type} (w : Nat) (k : Nat → α) : forceWP w k = k w := by
  cases w <;> rfl
def forceCons {α : Type} (l : List Nat) (k : List Nat → α) : α :=
  match l with
  | [] => k []
  | x :: xs => k (x :: xs)
theorem forceCons_eq {α : Type} (l : List Nat) (k : List Nat → α) : forceCons l k = k l := by
  cases l <;> rfl
def forceList {α : Type} (ws : List Nat) (k : List Nat → α) : α :=
  (List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun w _ next k => next (fun rest => k (w :: rest))) ws) k
theorem forceList_eq {α : Type} (ws : List Nat) (k : List Nat → α) : forceList ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceList ws (fun rest => k (w :: rest)) = _
    rw [ih]
def canonV2 (mask w : Nat) : Nat :=
  forceWP (Nat.land w mask) (fun v =>
    Bool.rec
      (Bool.rec
        (forceWP (Nat.xor mask v) (fun iv => Bool.rec iv v (Nat.blt v iv)))
        0 (Nat.beq v mask))
      0 (Nat.beq v 0))
theorem canonV2_eq (mask w : Nat) : canonV2 mask w = canon mask w := by
  unfold canonV2 canon bsel; dsimp only
  rw [forceWP_eq]
  change Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (forceWP (Nat.xor mask (w &&& mask)) (fun iv => Bool.rec (motive := fun _ => Nat) iv (w &&& mask) (Nat.blt (w &&& mask) iv)))
      0 (Nat.beq (w &&& mask) mask)) 0 (Nat.beq (w &&& mask) 0) = _
  rw [forceWP_eq]
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl
def HistValid (mask : Nat) (stock : List Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (z, x, y) :: rest =>
    (∃ op < 4, z = binOp mask op x y) ∧
    (x ∈ stock ∨ ∃ a b, (x, a, b) ∈ rest) ∧
    (y ∈ stock ∨ ∃ a b, (y, a, b) ∈ rest) ∧
    HistValid mask stock rest
def WsCovered (stock : List Nat) (hist : List (Nat × Nat × Nat)) (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w ∈ stock ∨ ∃ a b, (w, a, b) ∈ hist
theorem getD_mem_of_lt {l : List Nat} {i : Nat} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi
theorem childState_valid {mask token : Nat} {stock : List Nat}
    {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (hv : HistValid mask stock st.2.2) (hc : WsCovered stock st.2.2 st.2.1)
    (h : childState mask token st = some ch) :
    HistValid mask stock ch.2.2 ∧ WsCovered stock ch.2.2 ch.2.1 := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at hv hc
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok
      have hab : (token >>> 8) < ((token >>> 4) &&& 15) := by
        cases h1 : Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
        · exfalso; exact hok (Or.inl (Or.inr h1))
        · exact Nat.blt_eq.mp h1
      have hbl : ((token >>> 4) &&& 15) < ws.length := by
        cases h2 : Nat.blt ((token >>> 4) &&& 15) ws.length
        · exfalso; exact hok (Or.inr h2)
        · exact Nat.blt_eq.mp h2
      have hx : ws.getD (token >>> 8) 0 ∈ ws := getD_mem_of_lt (by omega)
      have hy : ws.getD ((token >>> 4) &&& 15) 0 ∈ ws := getD_mem_of_lt hbl
      have hop : ((token >>> 2) &&& 3) < 4 := by
        have := Nat.and_lt_two_pow (token >>> 2) (n := 2) (by omega : 3 < 2 ^ 2)
        simpa using this
      refine ⟨⟨⟨(token >>> 2) &&& 3, hop, rfl⟩, hc _ hx, hc _ hy, hv⟩, ?_⟩
      intro w hw
      rcases insertSorted_mem.mp hw with rfl | hrest
      · exact Or.inr ⟨_, _, List.mem_cons_self⟩
      · have hwm : w ∈ ws := (dropVal_mem.mp (dropVal_mem.mp hrest).1).1
        rcases hc w hwm with hst | ⟨a, b, hmem⟩
        · exact Or.inl hst
        · exact Or.inr ⟨a, b, List.mem_cons_of_mem _ hmem⟩
theorem dagTrace_valid {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) :
    HistValid mask stock st.2.2 ∧ WsCovered stock st.2.2 st.2.1 := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s →
      HistValid mask stock s.2.2 ∧ WsCovered stock s.2.2 s.2.1 from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s
        exact ⟨trivial, fun w hw => Or.inl (subsetWords_subset stock _ w hw)⟩
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p =>
        rw [hp] at h
        have ⟨hv, hc⟩ := ih _ _ hp
        exact childState_valid hv hc h
theorem addUniq_mem {w u : Nat} {l : List Nat} : u ∈ addUniq w l ↔ u = w ∨ u ∈ l := by
  unfold addUniq
  cases h : l.contains w
  · simp [List.mem_cons]
  · simp only [ite_true]
    have hw : w ∈ l := List.contains_iff_mem.mp h
    constructor
    · exact Or.inr
    · rintro (rfl | hu); exact hw; exact hu
theorem recipeStart_mem {cut : Nat} {stock ws : List Nat} {u : Nat} :
    u ∈ recipeStart cut stock ws ↔ ∃ w ∈ ws, canon cut w = u ∧ ¬Avail stock u := by
  induction ws with
  | nil => simp [recipeStart]
  | cons w ws ih =>
    change u ∈ (if availB stock (canon cut w) then recipeStart cut stock ws
                else addUniq (canon cut w) (recipeStart cut stock ws)) ↔ _
    cases ha : availB stock (canon cut w)
    · simp only [Bool.false_eq_true, ite_false, addUniq_mem, ih]
      have hna : ¬Avail stock (canon cut w) := fun h => by rw [availB_spec.mpr h] at ha; exact Bool.noConfusion ha
      constructor
      · rintro (rfl | ⟨w', hw', rfl, hnu⟩)
        · exact ⟨w, List.mem_cons_self, rfl, hna⟩
        · exact ⟨w', List.mem_cons_of_mem _ hw', rfl, hnu⟩
      · rintro ⟨w', hw', rfl, hnu⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr ⟨w', hw', rfl, hnu⟩
    · simp only [ite_true, ih]
      have hya : Avail stock (canon cut w) := availB_spec.mp ha
      constructor
      · rintro ⟨w', hw', rfl, hnu⟩; exact ⟨w', List.mem_cons_of_mem _ hw', rfl, hnu⟩
      · rintro ⟨w', hw', rfl, hnu⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact absurd hya hnu
        · exact ⟨w', hw', rfl, hnu⟩
theorem recipeClose_sub {cut : Nat} {stock : List Nat} {hist : List (Nat × Nat × Nat)} {acc : List Nat} :
    ∀ u ∈ acc, u ∈ recipeClose cut stock hist acc := by
  induction hist generalizing acc with
  | nil => intro u hu; exact hu
  | cons r hist ih =>
    obtain ⟨w, a, b⟩ := r
    intro u hu
    change u ∈ (if acc.contains (canon cut w) then
      let va := canon cut a; let vb := canon cut b
      let acc1 := if availB stock va then acc else addUniq va acc
      let acc2 := if availB stock vb then acc1 else addUniq vb acc1
      recipeClose cut stock hist acc2
    else recipeClose cut stock hist acc)
    split
    · apply ih
      have h1 : u ∈ (if availB stock (canon cut a) then acc else addUniq (canon cut a) acc) := by
        split; exact hu; exact addUniq_mem.mpr (Or.inr hu)
      split; exact h1; exact addUniq_mem.mpr (Or.inr h1)
    · exact ih u hu
theorem recipeClose_nil (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) :
    recipeClose cut stock hist [] = [] := by
  induction hist with
  | nil => rfl
  | cons r hist ih =>
    obtain ⟨w, a, b⟩ := r
    change (if [].contains (canon cut w) then _ else recipeClose cut stock hist []) = []
    exact ih
theorem recipeClose_mono {cut : Nat} {stock : List Nat} {hist : List (Nat × Nat × Nat)} :
    ∀ {A B : List Nat}, (∀ u ∈ A, u ∈ B) →
      ∀ u ∈ recipeClose cut stock hist A, u ∈ recipeClose cut stock hist B := by
  induction hist with
  | nil => intro A B hAB u hu; exact hAB u hu
  | cons r hist ih =>
    obtain ⟨w, a, b⟩ := r
    intro A B hAB u hu
    change u ∈ (if A.contains (canon cut w) then
      let acc1 := if availB stock (canon cut a) then A else addUniq (canon cut a) A
      let acc2 := if availB stock (canon cut b) then acc1 else addUniq (canon cut b) acc1
      recipeClose cut stock hist acc2
    else recipeClose cut stock hist A) at hu
    change u ∈ (if B.contains (canon cut w) then
      let acc1 := if availB stock (canon cut a) then B else addUniq (canon cut a) B
      let acc2 := if availB stock (canon cut b) then acc1 else addUniq (canon cut b) acc1
      recipeClose cut stock hist acc2
    else recipeClose cut stock hist B)
    cases hA : A.contains (canon cut w)
    · simp only [hA, Bool.false_eq_true, ite_false] at hu
      cases hB : B.contains (canon cut w)
      · simp only [Bool.false_eq_true, ite_false]; exact ih hAB u hu
      · simp only [ite_true]
        apply ih _ u hu
        intro x hx
        have h1 : x ∈ (if availB stock (canon cut a) then B else addUniq (canon cut a) B) := by
          split; exact hAB x hx; exact addUniq_mem.mpr (Or.inr (hAB x hx))
        split; exact h1; exact addUniq_mem.mpr (Or.inr h1)
    · have hwB : B.contains (canon cut w) = true := List.contains_iff_mem.mpr (hAB _ (List.contains_iff_mem.mp hA))
      simp only [hA, ite_true] at hu
      simp only [hwB, ite_true]
      apply ih _ u hu
      intro x hx
      have h1 : ∀ y, y ∈ (if availB stock (canon cut a) then A else addUniq (canon cut a) A) →
          y ∈ (if availB stock (canon cut a) then B else addUniq (canon cut a) B) := by
        intro y hy
        cases hca : availB stock (canon cut a)
        · simp only [hca, Bool.false_eq_true, ite_false, addUniq_mem] at hy ⊢
          rcases hy with rfl | hy; exact Or.inl rfl; exact Or.inr (hAB y hy)
        · simp only [hca, ite_true] at hy ⊢; exact hAB y hy
      cases hcb : availB stock (canon cut b)
      · simp only [hcb, Bool.false_eq_true, ite_false, addUniq_mem] at hx ⊢
        rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (h1 x hx)
      · simp only [hcb, ite_true] at hx ⊢; exact h1 x hx
noncomputable def buildFrom (cut : Nat) (bstock : List Nat) (S : Finset Nat) :
    List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (z, x, y) :: rest =>
    let vs := buildFrom cut bstock S rest
    let v := canon cut z
    let := Classical.propDecidable
    if v ∈ S ∧ ¬Avail (vs ++ bstock) v ∧ Avail (vs ++ bstock) (canon cut x) ∧ Avail (vs ++ bstock) (canon cut y)
    then vs ++ [v] else vs
theorem buildFrom_builds {mask cut : Nat} {stock bstock : List Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) :
    ∀ {hist : List (Nat × Nat × Nat)}, HistValid mask stock hist →
      BuildsBin cut bstock (buildFrom cut bstock S hist)
  | [], _ => trivial
  | (z, x, y) :: rest, ⟨⟨op, hop, hz⟩, _, _, hrest⟩ => by
    unfold buildFrom; dsimp only
    have ih := buildFrom_builds (bstock := bstock) (S := S) sub hrest
    split
    · rename_i hcond
      obtain ⟨_, hna, hax, hay⟩ := hcond
      have hgate : GateBin cut (buildFrom cut bstock S rest ++ bstock) (canon cut z) := by
        have hsub := canon_sub_binOp (op := op) (a := x) (b := y) sub
        rw [← hz] at hsub
        rcases hsub with h0 | hx | hy | ⟨op', hop', heq⟩
        · exact absurd (Or.inl h0) hna
        · exact absurd (hx ▸ hax) hna
        · exact absurd (hy ▸ hay) hna
        · exact ⟨canon cut x, canon cut y, op', hop', hax, hay, heq⟩
      exact builds_append ih ⟨hgate, trivial⟩
    · exact ih
theorem buildFrom_nodup_sub (cut : Nat) (bstock : List Nat) (S : Finset Nat) :
    ∀ (hist : List (Nat × Nat × Nat)),
      (buildFrom cut bstock S hist).Nodup ∧ ∀ u ∈ buildFrom cut bstock S hist, u ∈ S
  | [] => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | (z, x, y) :: rest => by
    unfold buildFrom; dsimp only
    obtain ⟨hnd, hsub⟩ := buildFrom_nodup_sub cut bstock S rest
    split
    · rename_i hcond
      obtain ⟨hvS, hna, _, _⟩ := hcond
      have hnm : canon cut z ∉ buildFrom cut bstock S rest := fun hm =>
        hna (Or.inr (List.mem_append_left bstock hm))
      refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => by
        rw [List.mem_singleton.mp hb] at heq; exact hnm (heq ▸ ha)⟩, ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hsub u hu
      · rw [List.mem_singleton.mp hu]; exact hvS
    · exact ⟨hnd, hsub⟩
theorem buildFrom_mono_avail (cut : Nat) (bstock : List Nat) (S : Finset Nat)
    (r : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) {u : Nat}
    (hu : Avail (buildFrom cut bstock S rest ++ bstock) u) :
    Avail (buildFrom cut bstock S (r :: rest) ++ bstock) u := by
  obtain ⟨z, x, y⟩ := r
  unfold buildFrom; dsimp only
  split
  · exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hu
  · exact hu
theorem buildFrom_covers {mask cut : Nat} {stock bstock : List Nat} {S : Finset Nat}
    (hstk : ∀ s ∈ stock, Avail bstock (canon cut s)) :
    ∀ {hist : List (Nat × Nat × Nat)}, HistValid mask stock hist →
      ∀ (acc : List Nat),
        (∀ u ∈ acc, Avail bstock u ∨ ∃ z x y, (z, x, y) ∈ hist ∧ canon cut z = u) →
        (∀ u ∈ recipeClose cut bstock hist acc, u ∈ S) →
        ∀ u ∈ acc, Avail (buildFrom cut bstock S hist ++ bstock) u
  | [], _, acc, hcov, _, u, hu => by
    rcases hcov u hu with ha | ⟨_, _, _, hm, _⟩
    · exact avail_weaken (fun w hw => List.mem_append_right _ hw) ha
    · exact nomatch hm
  | (z, x, y) :: rest, ⟨_, hxc, hyc, hrest⟩, acc, hcov, hS, u, hu => by
    cases hcz : acc.contains (canon cut z)
    · have hnz : canon cut z ∉ acc := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcz; exact Bool.noConfusion hcz
      have hS' : ∀ v ∈ recipeClose cut bstock rest acc, v ∈ S := by
        intro v hv; apply hS v
        change v ∈ (if acc.contains (canon cut z) then _ else recipeClose cut bstock rest acc)
        simp only [hcz, Bool.false_eq_true, ite_false]; exact hv
      have hcov' : ∀ v ∈ acc, Avail bstock v ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = v := by
        intro v hv
        rcases hcov v hv with ha | ⟨z', x', y', hm, heq⟩
        · exact Or.inl ha
        · rcases List.mem_cons.mp hm with hhead | htail
          · rcases Prod.mk.inj hhead with ⟨rfl, _⟩
            exact absurd (heq ▸ hv) hnz
          · exact Or.inr ⟨z', x', y', htail, heq⟩
      exact buildFrom_mono_avail cut bstock S (z, x, y) rest
        (buildFrom_covers hstk hrest acc hcov' hS' u hu)
    · have hzacc : canon cut z ∈ acc := List.contains_iff_mem.mp hcz
      have hzS : canon cut z ∈ S := hS _ (recipeClose_sub _ hzacc)
      set acc1 := if availB bstock (canon cut x) then acc else addUniq (canon cut x) acc
      set acc2 := if availB bstock (canon cut y) then acc1 else addUniq (canon cut y) acc1
      have hS2 : ∀ v ∈ recipeClose cut bstock rest acc2, v ∈ S := by
        intro v hv; apply hS v
        change v ∈ (if acc.contains (canon cut z) then recipeClose cut bstock rest acc2 else _)
        simp only [hcz, ite_true]; exact hv
      let := Classical.propDecidable
      set acc' := acc2.filter (fun v => decide (Avail bstock v ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = v))
      have hsub' : ∀ v ∈ acc', v ∈ acc2 := fun v hv => (List.mem_filter.mp hv).1
      have hcov' : ∀ v ∈ acc', Avail bstock v ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = v :=
        fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
      have hS' : ∀ v ∈ recipeClose cut bstock rest acc', v ∈ S :=
        fun v hv => hS2 v (recipeClose_mono hsub' v hv)
      have hIH := buildFrom_covers hstk hrest acc' hcov' hS'
      have hacc_sub2 : ∀ v ∈ acc, v ∈ acc2 := by
        intro v hv
        have h1 : v ∈ acc1 := by
          unfold acc1; split; exact hv; exact addUniq_mem.mpr (Or.inr hv)
        unfold acc2; split; exact h1; exact addUniq_mem.mpr (Or.inr h1)
      have hax : Avail (buildFrom cut bstock S rest ++ bstock) (canon cut x) := by
        cases hbx : availB bstock (canon cut x)
        · have hx2 : canon cut x ∈ acc2 := by
            have hx1 : canon cut x ∈ acc1 := by
              unfold acc1; simp only [hbx, Bool.false_eq_true, ite_false]; exact addUniq_mem.mpr (Or.inl rfl)
            unfold acc2; split; exact hx1; exact addUniq_mem.mpr (Or.inr hx1)
          have hpx : Avail bstock (canon cut x) ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = canon cut x := by
            rcases hxc with hs | ⟨a, b, hm⟩
            · exact Or.inl (hstk x hs)
            · exact Or.inr ⟨x, a, b, hm, rfl⟩
          exact hIH _ (List.mem_filter.mpr ⟨hx2, decide_eq_true hpx⟩)
        · exact avail_weaken (fun w hw => List.mem_append_right _ hw) (availB_spec.mp hbx)
      have hay : Avail (buildFrom cut bstock S rest ++ bstock) (canon cut y) := by
        cases hby : availB bstock (canon cut y)
        · have hy2 : canon cut y ∈ acc2 := by
            unfold acc2; simp only [hby, Bool.false_eq_true, ite_false]; exact addUniq_mem.mpr (Or.inl rfl)
          have hpy : Avail bstock (canon cut y) ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = canon cut y := by
            rcases hyc with hs | ⟨a, b, hm⟩
            · exact Or.inl (hstk y hs)
            · exact Or.inr ⟨y, a, b, hm, rfl⟩
          exact hIH _ (List.mem_filter.mpr ⟨hy2, decide_eq_true hpy⟩)
        · exact avail_weaken (fun w hw => List.mem_append_right _ hw) (availB_spec.mp hby)
      by_cases huz : u = canon cut z
      · subst huz
        unfold buildFrom; dsimp only
        split
        · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        · rename_i hneg
          by_cases ha : Avail (buildFrom cut bstock S rest ++ bstock) (canon cut z)
          · exact ha
          · exact absurd ⟨hzS, ha, hax, hay⟩ hneg
      · have hpu : Avail bstock u ∨ ∃ z' x' y', (z', x', y') ∈ rest ∧ canon cut z' = u := by
          rcases hcov u hu with ha | ⟨z', x', y', hm, heq⟩
          · exact Or.inl ha
          · rcases List.mem_cons.mp hm with hhead | htail
            · rcases Prod.mk.inj hhead with ⟨rfl, _⟩; exact absurd heq.symm huz
            · exact Or.inr ⟨z', x', y', htail, heq⟩
        exact buildFrom_mono_avail cut bstock S (z, x, y) rest
          (hIH u (List.mem_filter.mpr ⟨hacc_sub2 u hu, decide_eq_true hpu⟩))
def flatStartF (cut : Nat) (stock ws : List Nat) : Nat × List Nat :=
  List.rec (0, []) (fun w _ ih =>
    match ih with
    | (fl, acc) =>
      forceWP (canonV2 cut w) (fun v =>
        Bool.rec
          (Bool.rec
            (Bool.rec (fl, v :: acc) (fl, acc) (memN v acc))
            (fl, acc) (memN v stock))
          (forceWP (Nat.add fl 1) (fun fl1 => (fl1, acc)))
          (Nat.beq v 0))) ws
theorem flatStartF_eq (cut : Nat) (stock ws : List Nat) :
    flatStartF cut stock ws = (flatCount cut ws, recipeStart cut stock ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hstep : flatStartF cut stock (w :: ws) =
      match flatStartF cut stock ws with
      | (fl, acc) =>
        forceWP (canonV2 cut w) (fun v =>
          Bool.rec
            (Bool.rec
              (Bool.rec (fl, v :: acc) (fl, acc) (memN v acc))
              (fl, acc) (memN v stock))
            (forceWP (Nat.add fl 1) (fun fl1 => (fl1, acc)))
            (Nat.beq v 0)) := rfl
    rw [hstep, ih]; dsimp only; rw [forceWP_eq, canonV2_eq, forceWP_eq]
    change Bool.rec
        (Bool.rec
          (Bool.rec (flatCount cut ws, canon cut w :: recipeStart cut stock ws)
            (flatCount cut ws, recipeStart cut stock ws) (memN (canon cut w) (recipeStart cut stock ws)))
          (flatCount cut ws, recipeStart cut stock ws) (memN (canon cut w) stock))
        (Nat.add (flatCount cut ws) 1, recipeStart cut stock ws) (Nat.beq (canon cut w) 0) =
      (bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws),
       if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    simp only [memN_eq, availB, addUniq]
    have haux (b1 b2 b3 : Bool) :
        Bool.rec (Bool.rec (Bool.rec (flatCount cut ws, canon cut w :: recipeStart cut stock ws)
          (flatCount cut ws, recipeStart cut stock ws) b3)
          (flatCount cut ws, recipeStart cut stock ws) b2)
          (Nat.add (flatCount cut ws) 1, recipeStart cut stock ws) b1 =
        (bsel b1 (flatCount cut ws + 1) (flatCount cut ws),
         if (b1 || b2) = true then recipeStart cut stock ws
         else if b3 = true then recipeStart cut stock ws else canon cut w :: recipeStart cut stock ws) := by
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact haux _ _ _
def recipeCloseV2 (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      forceWP (canonV2 cut w) (fun v =>
        Bool.rec (next acc)
          (forceWP (canonV2 cut a) (fun va =>
            forceCons
              (Bool.rec (Bool.rec (Bool.rec (va :: acc) acc (memN va acc)) acc (memN va stock)) acc (Nat.beq va 0))
              (fun acc1 =>
                forceWP (canonV2 cut b) (fun vb =>
                  forceCons
                    (Bool.rec (Bool.rec (Bool.rec (vb :: acc1) acc1 (memN vb acc1)) acc1 (memN vb stock)) acc1 (Nat.beq vb 0))
                    next))))
          (memN v acc))) hist needed
theorem recipeCloseV2_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseV2 cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hstep : recipeCloseV2 cut stock ((w, a, b) :: hist) needed =
      forceWP (canonV2 cut w) (fun v =>
        Bool.rec (recipeCloseV2 cut stock hist needed)
          (forceWP (canonV2 cut a) (fun va =>
            forceCons
              (Bool.rec (Bool.rec (Bool.rec (va :: needed) needed (memN va needed)) needed (memN va stock)) needed (Nat.beq va 0))
              (fun acc1 =>
                forceWP (canonV2 cut b) (fun vb =>
                  forceCons
                    (Bool.rec (Bool.rec (Bool.rec (vb :: acc1) acc1 (memN vb acc1)) acc1 (memN vb stock)) acc1 (Nat.beq vb 0))
                    (recipeCloseV2 cut stock hist)))))
          (memN v needed)) := rfl
    rw [hstep]
    simp only [forceWP_eq, forceCons_eq, canonV2_eq, memN_eq]
    change Bool.rec (recipeCloseV2 cut stock hist needed) _ (needed.contains (canon cut w)) =
      (if needed.contains (canon cut w) then
        let va := canon cut a; let vb := canon cut b
        let acc1 := if availB stock va then needed else addUniq va needed
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        recipeClose cut stock hist acc2
      else recipeClose cut stock hist needed)
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only [ite_true]
      rw [ih]
      congr 1
      have hadd (v : Nat) (l : List Nat) :
          Bool.rec (Bool.rec (Bool.rec (v :: l) l (l.contains v)) l (stock.contains v)) l (Nat.beq v 0) =
          if availB stock v then l else addUniq v l := by
        dsimp only [availB, addUniq]
        have haux (b1 b2 b3 : Bool) :
            Bool.rec (Bool.rec (Bool.rec (v :: l) l b3) l b2) l b1 =
            if (b1 || b2) = true then l else if b3 = true then l else v :: l := by
          cases b1 <;> cases b2 <;> cases b3 <;> rfl
        exact haux _ _ _
      rw [hadd (canon cut a) needed, hadd (canon cut b)]
def boundClosesV2 (fuel : Nat) (ws : List Nat) (hist : List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, bstock, lower, _) := bound
  match flatStartF cut bstock ws with
  | (fl, start0) =>
    forceWP (Nat.sub fuel fl) (fun rem =>
      Bool.rec false
        (match start0 with
         | [] => true
         | s0 :: sr =>
           forceList (s0 :: sr) (fun start =>
             Bool.rec false
               (Nat.blt (Nat.add (lenN (recipeCloseV2 cut bstock hist start)) rem) lower)
               (Nat.blt (Nat.add (lenN start) rem) lower)))
        (Nat.blt rem lower))
theorem boundClosesV2_sound {mask goal : Nat} {stock : List Nat}
    {fuel : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (hg : canon bound.1 goal = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0)
    (hstk : ∀ s ∈ stock, Avail bound.2.1 (canon bound.1 s))
    (hv : HistValid mask stock hist) (hc : WsCovered stock hist ws)
    (nd : ws.Nodup) {k : Nat} (hk : k ≤ fuel)
    (hlive : LiveBin mask goal k ws.toFinset) :
    boundClosesV2 fuel ws hist bound = false := by
  obtain ⟨cut, bstock, lower, bgoal⟩ := bound
  dsimp only at hlow sub hg hnz hstk
  apply Bool.eq_false_iff.mpr
  intro hbc
  unfold boundClosesV2 at hbc; dsimp only at hbc
  rw [flatStartF_eq] at hbc; dsimp only at hbc
  simp only [forceWP_eq] at hbc
  cases h1 : Nat.blt (Nat.sub fuel (flatCount cut ws)) lower
  · rw [h1] at hbc; exact Bool.noConfusion hbc
  · rw [h1] at hbc; dsimp only at hbc
    have hlen_lt : (recipeClose cut bstock hist (recipeStart cut bstock ws)).length + (fuel - flatCount cut ws) < lower := by
      cases hs : recipeStart cut bstock ws with
      | nil =>
        rw [recipeClose_nil]; simp only [List.length_nil, Nat.zero_add]
        exact Nat.blt_eq.mp h1
      | cons s0 sr =>
        rw [hs] at hbc; dsimp only at hbc
        simp only [forceList_eq, recipeCloseV2_eq, lenN_eq] at hbc
        cases h2 : Nat.blt (Nat.add (s0 :: sr).length (Nat.sub fuel (flatCount cut ws))) lower
        · rw [h2] at hbc; exact Bool.noConfusion hbc
        · rw [h2] at hbc; dsimp only at hbc
          exact Nat.blt_eq.mp hbc
    set needed := recipeClose cut bstock hist (recipeStart cut bstock ws)
    set S := needed.toFinset
    set vs := buildFrom cut bstock S hist
    have hvbd : BuildsBin cut bstock vs := buildFrom_builds sub hv
    obtain ⟨hvnd, hvsub⟩ := buildFrom_nodup_sub cut bstock S hist
    have hvlen : vs.length ≤ needed.length := by
      rw [← List.toFinset_card_of_nodup hvnd]
      have hsubf : vs.toFinset ⊆ S := fun u hu => hvsub u (List.mem_toFinset.mp hu)
      exact Nat.le_trans (Finset.card_le_card hsubf) (List.toFinset_card_le needed)
    have hcov_start : ∀ u ∈ recipeStart cut bstock ws,
        Avail bstock u ∨ ∃ z x y, (z, x, y) ∈ hist ∧ canon cut z = u := by
      intro u hu
      obtain ⟨w, hww, rfl, hna⟩ := recipeStart_mem.mp hu
      rcases hc w hww with hws | ⟨a, b, hmem⟩
      · exact absurd (hstk w hws) hna
      · exact Or.inr ⟨w, a, b, hmem, rfl⟩
    have hvs_start := buildFrom_covers hstk hv (recipeStart cut bstock ws) hcov_start
      (fun u hu => List.mem_toFinset.mpr hu)
    have hsup : ∀ w ∈ ws.toFinset, Avail (vs ++ bstock) (canon cut w) := by
      intro w hw
      have hww : w ∈ ws := List.mem_toFinset.mp hw
      by_cases ha : Avail bstock (canon cut w)
      · exact avail_weaken (fun u hu => List.mem_append_right _ hu) ha
      · exact hvs_start _ (recipeStart_mem.mpr ⟨w, hww, rfl, ha⟩)
    have hgnf : canon cut goal ≠ 0 := hg.symm ▸ hnz
    obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (vs ++ bstock) hsup
    rw [← flatCount_card cut nd] at hylen
    have hboth := builds_append hvbd hybd
    have hfinal : Avail ((vs ++ ys) ++ bstock) bgoal := by
      rw [← hg]
      exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
    have heno := hlow (vs ++ ys) hboth hfinal
    simp only [List.length_append] at heno
    omega
def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm
def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))
def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm
def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))
def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws
theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all
theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)
theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])
def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws
def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))
theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl
def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps
def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps
def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps
theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]
theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl
theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih
theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]
def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi
theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl
theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h
def checkHintBoundV5 (goal negGoal fuel1 : Nat) (ws1 : List Nat) (hist1 : List (Nat × Nat × Nat))
    (bounds : List (Nat × List Nat × Nat × Nat)) (cid : Nat) : Bool :=
  match nthBound bounds cid with
  | some b => boundClosesV2 fuel1 ws1 hist1 b
  | none => Bool.rec true false (dagPartF ws1 goal negGoal)
theorem checkHintBoundV5_open {mask goal fuel1 cid : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {ws1 : List Nat} {hist1 : List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hstk : ∀ b ∈ bounds, ∀ s ∈ stock, Avail b.2.1 (canon b.1 s))
    (hv : HistValid mask stock hist1) (hc : WsCovered stock hist1 ws1)
    (nd : ws1.Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k ws1.toFinset) :
    checkHintBoundV5 goal (Nat.xor mask goal) fuel1 ws1 hist1 bounds cid = false := by
  unfold checkHintBoundV5
  cases hb : nthBound bounds cid with
  | some b =>
    dsimp only
    have hmem := nthBound_mem hb
    have hg := hgoals b hmem
    exact boundClosesV2_sound (hknown b hmem) (hsub b hmem) hg.1 hg.2 (hstk b hmem) hv hc nd hk hlive
  | none =>
    dsimp only
    have hdp : dagPartF ws1 goal (Nat.xor mask goal) = true := by
      have heq : dagPartF ws1 goal (Nat.xor mask goal) = dagPart ws1 goal (mask ^^^ goal) :=
        dagPartF_eq ws1 goal (mask ^^^ goal)
      rw [heq]; exact dagPart_live hgm hlive
    rw [hdp]
def hintCloseLeafV5 (goal negGoal ep cutBits cutMask : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (fuel1 : Nat) (ws1 : List Nat) (hist1 : List (Nat × Nat × Nat))
    (sp : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  Bool.rec (some (cur, h))
    (forceWP (Nat.land h 3) (fun tag =>
      Bool.rec
        (Bool.rec none
          (forceWP (Nat.shiftRight h 2) (fun h' => some (cur, h')))
          (checkHintBoundV5 goal negGoal fuel1 ws1 hist1 bounds tag))
        (forceWP (Nat.shiftRight h 2) (fun h1 =>
          forceWP (Nat.add 3 (Nat.land h1 cutMask)) (fun cid =>
            Bool.rec none
              (forceWP (Nat.shiftRight h1 cutBits) (fun h' => some (cur, h')))
              (checkHintBoundV5 goal negGoal fuel1 ws1 hist1 bounds cid))))
        (Nat.beq tag 3)))
    (Nat.beq (Nat.land ep sp) ep)
theorem hintCloseLeafV5_open {mask goal cutBits cutMask fuel1 : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {ws1 : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)} {h : Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hstk : ∀ b ∈ bounds, ∀ s ∈ stock, Avail b.2.1 (canon b.1 s))
    (hv : HistValid mask stock hist1) (hc : WsCovered stock hist1 ws1)
    (nd : ws1.Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k ws1.toFinset) :
    hintCloseLeafV5 goal (Nat.xor mask goal) (edgePack mask goal) cutBits cutMask bounds fuel1 ws1 hist1 (orSep ws1) cur h = none := by
  unfold hintCloseLeafV5
  rw [sepPack_live hgm hlive]; dsimp only
  rw [forceWP_eq]
  cases Nat.beq (Nat.land h 3) 3
  · dsimp only
    rw [checkHintBoundV5_open hgm hknown hsub hgoals hstk hv hc nd hk hlive]
  · dsimp only
    rw [forceWP_eq, forceWP_eq]
    rw [checkHintBoundV5_open hgm hknown hsub hgoals hstk hv hc nd hk hlive]
def stepLeafV5 (goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  match cur with
  | (t, dest) :: tl =>
    Bool.rec
      (hintCloseLeafV5 goal negGoal ep cutBits cutMask bounds fuel1 (z :: rest) hist1 (Nat.lor spZ baseSp) cur h)
      (Bool.rec none
        (match states dest with
         | none => none
         | some saved =>
           Bool.rec none (Bool.rec none (some (tl, h)) (eqListN saved.2.1 (insertSortedF z rest)))
             (Nat.beq saved.1 fuel1))
        (Nat.blt dest count))
      (Nat.beq tok t)
  | [] =>
    hintCloseLeafV5 goal negGoal ep cutBits cutMask bounds fuel1 (z :: rest) hist1 (Nat.lor spZ baseSp) [] h
theorem stepLeafV5_ref {mask goal cutBits cutMask count fuel1 z tok h : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    {res : List (Nat × Nat) × Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hstk : ∀ b ∈ bounds, ∀ s ∈ stock, Avail b.2.1 (canon b.1 s))
    (hv : HistValid mask stock hist1) (hc : WsCovered stock hist1 (z :: rest))
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (hok : stepLeafV5 goal (Nat.xor mask goal) (edgePack mask goal) cutBits cutMask count bounds states
      fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur h = some res) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hcl := hintCloseLeafV5_open (cutBits := cutBits) (cutMask := cutMask) (cur := cur) (h := h)
    hgm hknown hsub hgoals hstk hv hc nd hk hlive
  unfold stepLeafV5 at hok
  have hor : Nat.lor (sepPack z) (orSep rest) = orSep (z :: rest) := rfl
  rw [hor] at hok
  cases cur with
  | nil => dsimp only at hok; rw [hcl] at hok; cases hok
  | cons hd tl =>
    obtain ⟨t, dest⟩ := hd
    dsimp only at hok
    cases ht : Nat.beq tok t
    · rw [ht] at hok; dsimp only at hok; rw [hcl] at hok; cases hok
    · rw [ht] at hok; dsimp only at hok
      cases hlt : Nat.blt dest count
      · rw [hlt] at hok; dsimp only at hok; cases hok
      · rw [hlt] at hok; dsimp only at hok
        cases hst : states dest with
        | none => rw [hst] at hok; dsimp only at hok; cases hok
        | some saved =>
          rw [hst] at hok; dsimp only at hok
          cases hf : Nat.beq saved.1 fuel1
          · rw [hf] at hok; dsimp only at hok; cases hok
          · rw [hf] at hok; dsimp only at hok
            cases heq : eqListN saved.2.1 (insertSortedF z rest)
            · rw [heq] at hok; dsimp only at hok; cases hok
            · rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at heq
              exact ⟨dest, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, heq⟩
def checkKeepsV5 (goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  match (Bool.rec
    (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur h)
    (some (cur, h)) (Nat.blt fuel (Nat.sub n 1)) : Option (List (Nat × Nat) × Nat)) with
  | none => none
  | some (c1, h1) =>
    match (Bool.rec
      (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1 h1)
      (some (c1, h1)) (Nat.blt fuel n) : Option (List (Nat × Nat) × Nat)) with
    | none => none
    | some (c2, h2) =>
      match (Bool.rec
        (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2 h2)
        (some (c2, h2)) (Nat.blt fuel n) : Option (List (Nat × Nat) × Nat)) with
      | none => none
      | some (c3, h3) =>
        Bool.rec
          (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3 h3)
          (some (c3, h3)) (Nat.blt fuel (Nat.add n 1))
theorem checkKeepsV5_at {goal negGoal ep cutBits cutMask count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase h : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)}
    {cur : List (Nat × Nat)} {res : List (Nat × Nat) × Nat}
    (hok : checkKeepsV5 goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur h = some res)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c hh r, stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c hh = some r
    | true, false => Nat.blt fuel n = true ∨ ∃ c hh r, stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c hh = some r
    | false, true => Nat.blt fuel n = true ∨ ∃ c hh r, stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c hh = some r
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c hh r, stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c hh = some r := by
  unfold checkKeepsV5 at hok
  cases hp0 : (Bool.rec (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur h)
    (some (cur, h)) (Nat.blt fuel (Nat.sub n 1)) : Option (List (Nat × Nat) × Nat)) with
  | none => rw [hp0] at hok; dsimp only at hok; cases hok
  | some p1 =>
    obtain ⟨c1, h1⟩ := p1
    rw [hp0] at hok; dsimp only at hok
    cases hp1 : (Bool.rec (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1 h1)
      (some (c1, h1)) (Nat.blt fuel n) : Option (List (Nat × Nat) × Nat)) with
    | none => rw [hp1] at hok; dsimp only at hok; cases hok
    | some p2 =>
      obtain ⟨c2, h2⟩ := p2
      rw [hp1] at hok; dsimp only at hok
      cases hp2 : (Bool.rec (stepLeafV5 goal negGoal ep cutBits cutMask count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2 h2)
        (some (c2, h2)) (Nat.blt fuel n) : Option (List (Nat × Nat) × Nat)) with
      | none => rw [hp2] at hok; dsimp only at hok; cases hok
      | some p3 =>
        obtain ⟨c3, h3⟩ := p3
        rw [hp2] at hok; dsimp only at hok
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, h, (c1, h1), hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, h2, (c3, h3), hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, h1, (c2, h2), hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at hok; exact Or.inr ⟨c3, h3, res, hok⟩
          · exact Or.inl rfl
def checkOpV5 (mask goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  forceWP (canonV2 mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWP (sepPack z) (fun spZ =>
          checkKeepsV5 goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur h))
        (some (cur, h)) (memN z ws0))
      (some (cur, h)) (Nat.beq z 0))
def check4OpsV5 (mask goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  match checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur h with
  | none => none
  | some (c1, h1) =>
    match checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 h1 with
    | none => none
    | some (c2, h2) =>
      match checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 h2 with
      | none => none
      | some (c3, h3) =>
        checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3 h3
theorem check4OpsV5_at {mask goal negGoal ep cutBits cutMask count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op h : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)}
    {cur : List (Nat × Nat)} {res : List (Nat × Nat) × Nat}
    (hop : op < 4)
    (hok : check4OpsV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur h = some res) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c hh r, checkKeepsV5 goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n z (sepPack z)
        spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c hh = some r := by
  unfold check4OpsV5 at hok
  have extract (rawZ op' : Nat) (c0 : List (Nat × Nat)) (h0 : Nat) (r0 : List (Nat × Nat) × Nat)
      (hz : canon mask rawZ = binOp mask op' x y)
      (hrun : checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y rawZ op'
        spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0 h0 = some r0) :
      binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
        ∃ c hh r, checkKeepsV5 goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n (binOp mask op' x y)
          (sepPack (binOp mask op' x y)) spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB
          ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c hh = some r := by
    unfold checkOpV5 at hrun
    rw [forceWP_eq, canonV2_eq, hz] at hrun
    cases hz0 : Nat.beq (binOp mask op' x y) 0
    · rw [hz0] at hrun; dsimp only at hrun
      cases hm : memN (binOp mask op' x y) ws0
      · rw [hm] at hrun; dsimp only at hrun
        rw [forceWP_eq] at hrun
        exact Or.inr (Or.inr ⟨c0, h0, r0, hrun⟩)
      · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
    · exact Or.inl (Nat.beq_eq.mp hz0)
  cases hp0 : checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur h with
  | none => rw [hp0] at hok; dsimp only at hok; cases hok
  | some p1 =>
    obtain ⟨c1, h1⟩ := p1; rw [hp0] at hok; dsimp only at hok
    cases hp1 : checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 h1 with
    | none => rw [hp1] at hok; dsimp only at hok; cases hok
    | some p2 =>
      obtain ⟨c2, h2⟩ := p2; rw [hp1] at hok; dsimp only at hok
      cases hp2 : checkOpV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 h2 with
      | none => rw [hp2] at hok; dsimp only at hok; cases hok
      | some p3 =>
        obtain ⟨c3, h3⟩ := p3; rw [hp2] at hok; dsimp only at hok
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur h (c1, h1) rfl hp0
        · exact extract _ 1 c1 h1 (c2, h2) rfl hp1
        · exact extract _ 2 c2 h2 (c3, h3) rfl hp2
        · exact extract _ 3 c3 h3 res rfl hok
def loopB_V5 (mask goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | 0, _, c, h => some (c, h)
  | rem + 1, b, cur, h =>
    forceWP (getDN ws0 b) (fun y =>
      forceList (dropValF true y ws0) (fun wsNoB =>
        forceList (dropValF true y wsNoA) (fun wsNoAB =>
          forceWP (orSepSkip y ps) (fun spNoB =>
            forceWP (orSepSkip2 x y ps) (fun spNoAB =>
              forceWP (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) (fun tokAB =>
                match check4OpsV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur h with
                | none => none
                | some (cur1, h1) =>
                  loopB_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1 h1))))))
theorem loopB_V5_at {mask goal negGoal ep cutBits cutMask count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b h : Nat} {cur : List (Nat × Nat)} {res : List (Nat × Nat) × Nat}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (hok : loopB_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur h = some res) :
    let y := getDN ws0 b
    ∃ c hh r, check4OpsV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c hh = some r := by
  induction rem generalizing b0 cur h with
  | zero => omega
  | succ r ih =>
    unfold loopB_V5 at hok
    rw [forceWP_eq, forceList_eq, forceList_eq, forceWP_eq, forceWP_eq, forceWP_eq] at hok
    cases hp : check4OpsV5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur h with
    | none => rw [hp] at hok; dsimp only at hok; cases hok
    | some p1 =>
      obtain ⟨cur1, h1⟩ := p1; rw [hp] at hok; dsimp only at hok
      by_cases heq : b = b0
      · subst heq; exact ⟨cur, h, (cur1, h1), hp⟩
      · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) hok
def loopA_V5 (mask goal negGoal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | 0, _, c, h => some (c, h)
  | rem + 1, a, cur, h =>
    forceWP (getDN ws0 a) (fun x =>
      forceList (dropValF true x ws0) (fun wsNoA =>
        forceWP (Nat.xor mask x) (fun nx =>
          forceWP (orSepSkip x ps) (fun spNoA =>
            match loopB_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur h with
            | none => none
            | some (cur1, h1) =>
              loopA_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1 h1))))
theorem loopA_V5_at {mask goal negGoal ep cutBits cutMask count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a h : Nat} {cur : List (Nat × Nat)} {res : List (Nat × Nat) × Nat}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (hok : loopA_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur h = some res) :
    let x := getDN ws0 a
    ∃ c hh r, loopB_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c hh = some r := by
  induction rem generalizing a0 cur h with
  | zero => omega
  | succ r ih =>
    unfold loopA_V5 at hok
    rw [forceWP_eq, forceList_eq, forceWP_eq, forceWP_eq] at hok
    cases hp : loopB_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur h with
    | none => rw [hp] at hok; dsimp only at hok; cases hok
    | some p1 =>
      obtain ⟨cur1, h1⟩ := p1; rw [hp] at hok; dsimp only at hok
      by_cases heq : a = a0
      · subst heq; exact ⟨cur, h, (cur1, h1), hp⟩
      · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) hok
def dagCheckNodeV5 (mask goal ep cutBits cutMask : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (nodeHints : Nat → Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      forceWP (lenN ws0) (fun n =>
        Bool.rec
          (Bool.rec
            (Bool.rec false
              (forceW (Nat.xor mask goal) (fun negGoal =>
                forceW (Nat.sub fuel 1) (fun fuel1 =>
                  forceSepPairs ws0 (fun ps =>
                    forceW (orSepAll ps) (fun spAll =>
                      forceW (nodeHints (Nat.add i 1)) (fun h0 =>
                        match loopA_V5 mask goal negGoal ep cutBits cutMask count bounds states fuel fuel1 n spAll ws0 ps hist n 0 (cursors (Nat.add i 1)) h0 with
                        | none => false
                        | some _ => true))))))
              (Nat.blt n 17))
            true (Nat.beq fuel 0))
          false (memN goal ws0)))
def stepRootV5 (goal negGoal ep cutBits cutMask count fuel : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) (h : Nat) : Option (List (Nat × Nat) × Nat) :=
  Bool.rec
    (match cur with
     | (t, dest) :: tl =>
       Bool.rec
         (hintCloseLeafV5 goal negGoal ep cutBits cutMask bounds fuel ws [] (orSep ws) cur h)
         (Bool.rec none
           (match states dest with
            | none => none
            | some saved =>
              Bool.rec none (Bool.rec none (some (tl, h)) (eqListN saved.2.1 ws)) (Nat.beq saved.1 fuel))
           (Nat.blt dest count))
         (Nat.beq tok t)
     | [] =>
       hintCloseLeafV5 goal negGoal ep cutBits cutMask bounds fuel ws [] (orSep ws) [] h)
    (some (cur, h)) (Nat.blt (Nat.add fuel 1) (lenN ws))
def loopRootsV5 (goal negGoal ep cutBits cutMask count fuel : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | 0, _, c, h => some (c, h)
  | rem + 1, tok, cur, h =>
    forceList (subsetWordsF stock tok) (fun ws =>
      match stepRootV5 goal negGoal ep cutBits cutMask count fuel bounds states ws tok cur h with
      | none => none
      | some (cur1, h1) =>
        loopRootsV5 goal negGoal ep cutBits cutMask count fuel bounds states stock rem (Nat.add tok 1) cur1 h1)
def dagCheckRootsV5 (mask goal ep cutBits cutMask count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (rootHint : Nat) (stock : List Nat) (fuel : Nat) : Bool :=
  match loopRootsV5 goal (Nat.xor mask goal) ep cutBits cutMask count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur rootHint with
  | none => false
  | some _ => true
theorem loopRootsV5_at {goal negGoal ep cutBits cutMask count fuel : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok h : Nat} {cur : List (Nat × Nat)} {res : List (Nat × Nat) × Nat}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (hok : loopRootsV5 goal negGoal ep cutBits cutMask count fuel bounds states stock rem t0 cur h = some res) :
    ∃ c hh r, stepRootV5 goal negGoal ep cutBits cutMask count fuel bounds states (subsetWordsF stock tok) tok c hh = some r := by
  induction rem generalizing t0 cur h with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV5 at hok
    rw [forceList_eq] at hok
    cases hp : stepRootV5 goal negGoal ep cutBits cutMask count fuel bounds states (subsetWordsF stock t0) t0 cur h with
    | none => rw [hp] at hok; dsimp only at hok; cases hok
    | some p1 =>
      obtain ⟨cur1, h1⟩ := p1; rw [hp] at hok; dsimp only at hok
      by_cases heq : tok = t0
      · subst heq; exact ⟨cur, h, (cur1, h1), hp⟩
      · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) hok
theorem dagAllNodesV5 {mask goal cutBits cutMask fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)} {nodeHints : Nat → Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hstk : ∀ b ∈ bounds, ∀ s ∈ stock, Avail b.2.1 (canon b.1 s))
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV5 mask goal (edgePack mask goal) cutBits cutMask bounds count
      (dagTrace mask stock fuel forest) cursors nodeHints i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    obtain ⟨hv, hcov⟩ := dagTrace_valid htr
    dsimp only at hv hcov
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV5 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, forceWP_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceW_eq, forceW_eq, forceSepPairs_eq, forceW_eq, forceW_eq] at hchk
          cases hloop : loopA_V5 mask goal (Nat.xor mask goal) (edgePack mask goal) cutBits cutMask count bounds
              (dagTrace mask stock fuel forest) rem (Nat.sub rem 1) ws.length (orSepAll (mapSep ws)) ws (mapSep ws) hist
              ws.length 0 (cursors (Nat.add i 1)) (nodeHints (Nat.add i 1)) with
          | none => rw [hloop] at hchk; exact Bool.noConfusion hchk
          | some resA =>
            have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
            have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
            obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
            obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
            have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
            have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
                ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                  ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                  ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                  binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                  LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                    (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
              by_cases hlt : ia0 < ib0
              · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                  by simp only [hlt, ite_true]; exact hea0,
                  by simp only [hlt, ite_true]; exact heb0,
                  by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
              · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
                have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                    dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                  ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
                exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                  by simp only [hlt, ite_false]; exact heb0,
                  by simp only [hlt, ite_false]; exact hea0,
                  by rw [hea0, heb0, hopEq],
                  by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
            obtain ⟨cA, hA, rA, hB⟩ := loopA_V5_at (a := a) (Nat.zero_le a) (by omega) hloop
            obtain ⟨cB, hB', rB, hO⟩ := loopB_V5_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
            simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
            set x := ws.getD a 0
            set y := ws.getD b 0
            set z := binOp mask op x y
            have hznz : z ≠ 0 := hzeq.symm ▸ hz0
            have hznm : ws.contains z = false := by
              cases h : ws.contains z
              · rfl
              · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
            rcases check4OpsV5_at hop_lt hO with hz' | hcm | ⟨cK, hK', rK, hK⟩
            · exact hznz hz'
            · rw [hznm] at hcm; exact Bool.noConfusion hcm
            · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
              have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
              have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
              have hzNotW : z ∉ ws := fun hm => by
                have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
              have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
                dropVal_comm x y ws
              set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
              have hv' : HistValid mask stock ((z, x, y) :: hist) :=
                ⟨⟨op, hop_lt, rfl⟩, hcov x hxM, hcov y hyM, hv⟩
              have hcov' : WsCovered stock ((z, x, y) :: hist) (z :: rest) := by
                intro w hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact Or.inr ⟨x, y, List.mem_cons_self⟩
                · have hwm : w ∈ ws := (dropVal_mem.mp (dropVal_mem.mp hw').1).1
                  rcases hcov w hwm with hst | ⟨u, v, hm⟩
                  · exact Or.inl hst
                  · exact Or.inr ⟨u, v, List.mem_cons_of_mem _ hm⟩
              have hnd_u : (z :: rest).Nodup :=
                List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                  dropVal_nodup (dropVal_nodup nd)⟩
              have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
                ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
              have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
              have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
                ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
              have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
              have hlen' : (insertSorted z rest).length =
                  ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
                list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
              have hcard' : (insertSorted z rest).length ≤ rem := by
                have hnd_s : (insertSorted z rest).Nodup :=
                  insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
                have := liveBin_card_le hlive_s
                rw [List.toFinset_card_of_nodup hnd_s] at this; omega
              have h2len : 2 ≤ ws.length := by
                have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                  intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                  · exact List.mem_toFinset.mpr hxM
                  · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
                have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
                have hc := Finset.card_le_card hsub2
                rw [List.toFinset_card_of_nodup nd] at hc; omega
              have hka := checkKeepsV5_at hK keepA keepB
              have finish {tok' hh' : Nat} {c' : List (Nat × Nat)} {rr : List (Nat × Nat) × Nat}
                  (hstep : stepLeafV5 goal (Nat.xor mask goal) (edgePack mask goal) cutBits cutMask count bounds
                    (dagTrace mask stock fuel forest) (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c' hh' = some rr) : False := by
                obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                  stepLeafV5_ref hgm hknown hsub hgoals hstk hv' hcov' hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
                exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
              cases keepA <;> cases keepB
              · rcases hka with hwide | ⟨c', hh', rr, hst⟩
                · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
                · rw [hdropComm] at hst; exact finish hst
              · rcases hka with hwide | ⟨c', hh', rr, hst⟩
                · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
                · exact finish hst
              · rcases hka with hwide | ⟨c', hh', rr, hst⟩
                · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
                · exact finish hst
              · rcases hka with hwide | ⟨c', hh', rr, hst⟩
                · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
                · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk
def nodupB : List Nat → Bool
  | [] => true
  | w :: ws => !memN w ws && nodupB ws
theorem nodupB_spec {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
    unfold nodupB at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', memN_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1, ih h.2⟩
theorem kn_nil : KnownBin [] := fun _ h => nomatch h
theorem kn_cons {m : Nat} {s : List Nat} {l g : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (h : LowerBin m s g l) (hs : KnownBin bs) : KnownBin ((m, s, l, g) :: bs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hs b hb
def checkSliceMetaV5 (mask goal ep : Nat) (stock : List Nat)
    (bounds : List (Nat × List Nat × Nat × Nat)) : Bool :=
  Nat.beq (Nat.land goal mask) goal &&
  !Nat.beq goal 0 &&
  stock.all (fun w => Nat.beq (canon mask w) w) &&
  nodupB stock &&
  Nat.beq ep (edgePack mask goal) &&
  bounds.all (fun b =>
    Nat.beq (Nat.land mask b.1) b.1 &&
    Nat.beq (canon b.1 goal) b.2.2.2 &&
    !Nat.beq b.2.2.2 0 &&
    stock.all (fun s => availB b.2.1 (canon b.1 s)))
theorem lowerDagV5 {mask goal ep cutBits cutMask fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)} {nodeHints : Nat → Nat}
    (hknown : KnownBin bounds)
    (hroots : dagCheckRootsV5 mask goal ep cutBits cutMask count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) (nodeHints 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV5 mask goal ep cutBits cutMask bounds count
      (dagTraceF mask stock fuel forest) cursors nodeHints i = true)
    (hmeta : checkSliceMetaV5 mask goal ep stock bounds = true) :
    LowerBin mask stock goal (fuel + 1) := by
  unfold checkSliceMetaV5 at hmeta
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmeta
  obtain ⟨⟨⟨⟨⟨hgmB, hgnzB⟩, hcs⟩, hndB⟩, hepB⟩, hbdB⟩ := hmeta
  have hgm : Masked mask goal := Nat.beq_eq.mp hgmB
  have hgnz : goal ≠ 0 := fun h => by rw [h] at hgnzB; exact Bool.noConfusion hgnzB
  have snd : stock.Nodup := nodupB_spec hndB
  have hep : ep = edgePack mask goal := Nat.beq_eq.mp hepB
  have hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 := fun b hb => by
    have h := List.all_eq_true.mp hbdB b hb
    simp only [Bool.and_eq_true] at h
    exact Nat.beq_eq.mp h.1.1.1
  have hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := fun b hb => by
    have h := List.all_eq_true.mp hbdB b hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨Nat.beq_eq.mp h.1.1.2, fun h0 => by rw [h0] at h; exact Bool.noConfusion h.1.2⟩
  have hstkB : ∀ b ∈ bounds, stock.all (fun s => availB b.2.1 (canon b.1 s)) = true := fun b hb => by
    have h := List.all_eq_true.mp hbdB b hb
    simp only [Bool.and_eq_true] at h
    exact h.2
  subst hep
  have hstk : ∀ b ∈ bounds, ∀ s ∈ stock, Avail b.2.1 (canon b.1 s) := fun b hb s hs =>
    availB_spec.mp (List.all_eq_true.mp (hstkB b hb) s hs)
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV5 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  cases hrl : loopRootsV5 goal (Nat.xor mask goal) (edgePack mask goal) cutBits cutMask count fuel bounds
      (dagTrace mask stock fuel forest) stock (2 ^ stock.length) 0 (cursors 0) (nodeHints 0) with
  | none => rw [hrl] at hroots; exact Bool.noConfusion hroots
  | some resR =>
    obtain ⟨c, hh, rr, hsr⟩ := loopRootsV5_at (tok := tok) (Nat.zero_le tok) (by omega) hrl
    rw [subsetWordsF_eq] at hsr
    have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
    have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
    have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
      have := liveBin_card_le hlive'
      rw [List.toFinset_card_of_nodup hnd] at this; omega
    have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
      rw [lenN_eq]
      cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
      · rfl
      · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
        omega
    have hcov0 : WsCovered stock [] (subsetWords stock tok) :=
      fun w hw => Or.inl (subsetWords_subset stock tok w hw)
    have hcl := hintCloseLeafV5_open (cutBits := cutBits) (cutMask := cutMask) (fuel1 := fuel) (hist1 := []) (cur := c) (h := hh)
      hgm hknown hsub hgoals hstk trivial hcov0 hnd (k := k) (by omega) hlive'
    unfold stepRootV5 at hsr
    rw [hnw] at hsr; dsimp only at hsr
    cases c with
    | nil => dsimp only at hsr; rw [hcl] at hsr; cases hsr
    | cons hd tl =>
      obtain ⟨t, dest⟩ := hd
      dsimp only at hsr
      cases ht : Nat.beq tok t
      · rw [ht] at hsr; dsimp only at hsr; rw [hcl] at hsr; cases hsr
      · rw [ht] at hsr; dsimp only at hsr
        cases hltc : Nat.blt dest count
        · rw [hltc] at hsr; dsimp only at hsr; cases hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest dest with
          | none => rw [htr2] at hsr; dsimp only at hsr; cases hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; dsimp only at hsr; cases hsr
            · rw [hf] at hsr; dsimp only at hsr
              cases heq : eqListN saved.2.1 (subsetWords stock tok)
              · rw [heq] at hsr; dsimp only at hsr; cases hsr
              · rw [eqListN_eq, beq_iff_eq] at heq
                exact dagAllNodesV5 hgm hknown hsub hgoals hstk snd hnodes fuel dest saved
                  (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (heq ▸ hlive')
def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)
def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))
def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    forceWP (Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask) (fun code =>
      unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc))
def unpackCursorV5 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    forceWP (Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask) (fun entry =>
      unpackListAux data (Nat.shiftRight entry sizeBits) w wMask tokBits tokMask (Nat.land entry sizeMask) [])
def unpackHintV5 (index data idxW idxMask lenBits lenMask : Nat) : Nat → Nat :=
  fun parent =>
    forceWP (Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask) (fun entry =>
      forceWP (Nat.land entry lenMask) (fun hlen =>
        Bool.rec
          (Nat.land (Nat.shiftRight data (Nat.shiftRight entry lenBits)) (Nat.sub (Nat.shiftLeft 1 hlen) 1))
          0 (Nat.beq hlen 0)))

def m_0 : Nat := 0xaaaa
def s_0 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_0 : Nat := 0x22a
def ep_0 : Nat := 0x28000000000000020800000000000002200000000000000000
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_0 : Nat → Nat := fun _ => 0
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_0 : Nat → Bool := dagCheckNodeV5 m_0 g_0 ep_0 1 1 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0 nh_0
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV5 m_0 g_0 ep_0 1 1 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) (nh_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 ch_0 = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → ch_0 i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV5 (kn_nil) rc_0 nc_0 (by decide +kernel)

def m_1 : Nat := 0xcccc
def s_1 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_1 : Nat := 0x44c
def ep_1 : Nat := 0x48000000000000040800000000000000000000000000000440
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_1 : Nat → Nat := fun _ => 0
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_1 : Nat → Bool := dagCheckNodeV5 m_1 g_1 ep_1 1 1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1 nh_1
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV5 m_1 g_1 ep_1 1 1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) (nh_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 ch_1 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → ch_1 i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV5 (kn_nil) rc_1 nc_1 (by decide +kernel)

def m_2 : Nat := 0xf0f0
def s_2 : List Nat := [0x5050, 0x3030, 0xf0]
def g_2 : Nat := 0x1070
def ep_2 : Nat := 0x60000000000000000000000000000010200000000000001040
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_2 : Nat → Nat := fun _ => 0
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_2 : Nat → Bool := dagCheckNodeV5 m_2 g_2 ep_2 1 1 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2 nh_2
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV5 m_2 g_2 ep_2 1 1 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) (nh_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 ch_2 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → ch_2 i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV5 (kn_nil) rc_2 nc_2 (by decide +kernel)

def m_3 : Nat := 0xff00
def s_3 : List Nat := [0x5500, 0x3300, 0xf00]
def g_3 : Nat := 0x1700
def ep_3 : Nat := 0x60000000000000012000000000000001400
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_3 : Nat → Nat := fun _ => 0
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_3 : Nat → Bool := dagCheckNodeV5 m_3 g_3 ep_3 1 1 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3 nh_3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV5 m_3 g_3 ep_3 1 1 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) (nh_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 ch_3 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → ch_3 i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV5 (kn_nil) rc_3 nc_3 (by decide +kernel)

def m_4 : Nat := 0xf000f00
def s_4 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_4 : Nat := 0x1000700
def ep_4 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_4 : Nat → Nat := fun _ => 0
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_4 : Nat → Bool := dagCheckNodeV5 m_4 g_4 ep_4 1 1 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4 nh_4
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV5 m_4 g_4 ep_4 1 1 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) (nh_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 ch_4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → ch_4 i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV5 (kn_nil) rc_4 nc_4 (by decide +kernel)

def m_5 : Nat := 0x22222222
def s_5 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_5 : Nat := 0x20222
def ep_5 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_5 : Nat → Nat := fun _ => 0
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_5 : Nat → Bool := dagCheckNodeV5 m_5 g_5 ep_5 1 1 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5 nh_5
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV5 m_5 g_5 ep_5 1 1 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) (nh_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 ch_5 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → ch_5 i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV5 (kn_nil) rc_5 nc_5 (by decide +kernel)

def m_6 : Nat := 0x30303030
def s_6 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_6 : Nat := 0x101030
def ep_6 : Nat := 0x10200000000000100020000000000000000000000000000000000000000000101000
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_6 : Nat → Nat := fun _ => 0
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_6 : Nat → Bool := dagCheckNodeV5 m_6 g_6 ep_6 1 1 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6 nh_6
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV5 m_6 g_6 ep_6 1 1 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) (nh_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 ch_6 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → ch_6 i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV5 (kn_nil) rc_6 nc_6 (by decide +kernel)

def m_7 : Nat := 0x33003300
def s_7 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_7 : Nat := 0x1001300
def ep_7 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_7 : Nat → Nat := fun _ => 0
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_7 : Nat → Bool := dagCheckNodeV5 m_7 g_7 ep_7 1 1 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7 nh_7
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV5 m_7 g_7 ep_7 1 1 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) (nh_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 ch_7 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → ch_7 i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV5 (kn_nil) rc_7 nc_7 (by decide +kernel)

def m_8 : Nat := 0x33330000
def s_8 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_8 : Nat := 0x1130000
def ep_8 : Nat := 0x120000000000000102000000000000000000000000000001100000
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_8 : Nat → Nat := fun _ => 0
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_8 : Nat → Bool := dagCheckNodeV5 m_8 g_8 ep_8 1 1 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8 nh_8
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV5 m_8 g_8 ep_8 1 1 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) (nh_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 ch_8 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → ch_8 i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV5 (kn_nil) rc_8 nc_8 (by decide +kernel)

def m_9 : Nat := 0x55005500
def s_9 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_9 : Nat := 0x1001500
def ep_9 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_9 : Nat → Nat := fun _ => 0
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_9 : Nat → Bool := dagCheckNodeV5 m_9 g_9 ep_9 1 1 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9 nh_9
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV5 m_9 g_9 ep_9 1 1 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) (nh_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 ch_9 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → ch_9 i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV5 (kn_nil) rc_9 nc_9 (by decide +kernel)

def m_10 : Nat := 0xcc000000cc
def s_10 : List Nat := [0x4400000044, 0xc0000000c, 0xcc]
def g_10 : Nat := 0x40000004c
def ep_10 : Nat := 0x4800000000000000000000000000000000000000040000000800000000000000000000000400000040
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_10 : Nat → Nat := fun _ => 0
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_10 : Nat → Bool := dagCheckNodeV5 m_10 g_10 ep_10 1 1 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10 nh_10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV5 m_10 g_10 ep_10 1 1 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) (nh_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 ch_10 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → ch_10 i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV5 (kn_nil) rc_10 nc_10 (by decide +kernel)

def m_11 : Nat := 0xa0a00000a0a
def s_11 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_11 : Nat := 0x20000020a
def ep_11 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_11 : Nat → Nat := fun _ => 0
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_11 : Nat → Bool := dagCheckNodeV5 m_11 g_11 ep_11 1 1 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11 nh_11
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV5 m_11 g_11 ep_11 1 1 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) (nh_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 ch_11 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → ch_11 i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV5 (kn_nil) rc_11 nc_11 (by decide +kernel)

def m_12 : Nat := 0xcc000000cc0000
def s_12 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_12 : Nat := 0x40000004c0000
def ep_12 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_12 : Nat → Nat := fun _ => 0
def f_12 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_12 : Nat → Bool := dagCheckNodeV5 m_12 g_12 ep_12 1 1 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12 nh_12
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV5 m_12 g_12 ep_12 1 1 1 bds_12 (dagTraceF m_12 s_12 3 f_12) (cur_12 0) (nh_12 0) s_12 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12 : treeBlockF 0 1 ch_12 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 1 → ch_12 i = true := fun _ h1 h2 => treeBlockF_at nb_12 h1 h2
theorem lb_12 : LowerBin m_12 s_12 g_12 4 :=
  lowerDagV5 (kn_nil) rc_12 nc_12 (by decide +kernel)

def m_13 : Nat := 0x202020202020202
def s_13 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_13 : Nat := 0x200020202
def ep_13 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_13 : Nat → Nat := fun _ => 0
def f_13 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_13 : Nat → Bool := dagCheckNodeV5 m_13 g_13 ep_13 1 1 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13 nh_13
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV5 m_13 g_13 ep_13 1 1 1 bds_13 (dagTraceF m_13 s_13 3 f_13) (cur_13 0) (nh_13 0) s_13 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13 : treeBlockF 0 1 ch_13 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 1 → ch_13 i = true := fun _ h1 h2 => treeBlockF_at nb_13 h1 h2
theorem lb_13 : LowerBin m_13 s_13 g_13 4 :=
  lowerDagV5 (kn_nil) rc_13 nc_13 (by decide +kernel)

def m_14 : Nat := 0x3030303000000000
def s_14 : List Nat := [0x1010101000000000, 0x30003000000000, 0x303000000000]
def g_14 : Nat := 0x10103000000000
def ep_14 : Nat := 0x1020000000000010002000000000000000000000000000000000000000000010100000000000
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_14 : Nat → Nat := fun _ => 0
def f_14 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_14 : Nat → Bool := dagCheckNodeV5 m_14 g_14 ep_14 1 1 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14 nh_14
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV5 m_14 g_14 ep_14 1 1 1 bds_14 (dagTraceF m_14 s_14 3 f_14) (cur_14 0) (nh_14 0) s_14 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 1 ch_14 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 1 → ch_14 i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin m_14 s_14 g_14 4 :=
  lowerDagV5 (kn_nil) rc_14 nc_14 (by decide +kernel)

def m_15 : Nat := 0x5500550000000000
def s_15 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_15 : Nat := 0x100150000000000
def ep_15 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000000000000000000
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_15 : Nat → Nat := fun _ => 0
def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_15 : Nat → Bool := dagCheckNodeV5 m_15 g_15 ep_15 1 1 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15 nh_15
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV5 m_15 g_15 ep_15 1 1 1 bds_15 (dagTraceF m_15 s_15 3 f_15) (cur_15 0) (nh_15 0) s_15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15 : treeBlockF 0 1 ch_15 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 1 → ch_15 i = true := fun _ h1 h2 => treeBlockF_at nb_15 h1 h2
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagV5 (kn_nil) rc_15 nc_15 (by decide +kernel)

def m_16 : Nat := 0x5555000000000000
def s_16 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_16 : Nat := 0x115000000000000
def ep_16 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0x7 2 3 1 1 3 7 4 15
def nh_16 : Nat → Nat := fun _ => 0
def f_16 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def ch_16 : Nat → Bool := dagCheckNodeV5 m_16 g_16 ep_16 1 1 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16 nh_16
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV5 m_16 g_16 ep_16 1 1 1 bds_16 (dagTraceF m_16 s_16 3 f_16) (cur_16 0) (nh_16 0) s_16 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16 : treeBlockF 0 1 ch_16 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 1 → ch_16 i = true := fun _ h1 h2 => treeBlockF_at nb_16 h1 h2
theorem lb_16 : LowerBin m_16 s_16 g_16 4 :=
  lowerDagV5 (kn_nil) rc_16 nc_16 (by decide +kernel)

def m_17 : Nat := 0xffff
def s_17 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_17 : Nat := 0x177f
def ep_17 : Nat := 0x68000000000000060800000000000012200000000000001440
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV5 0x8e11c2384708e11c2384708e11c2384618c118228c418630c218421841046084017e2fc1f0bd17a0f05e03b1742e45c0b715f09e0fc1781f01e00b001 0xa524a84ca534a5349c249014a14c9c348c149d349a4c974890348c2490348c24894d71457d356d25844d4c455c354825824d72457e356926784d344554352815774a73466e466946643d2c3540252415624d4e455e35594d354555353c262016534a4f464a46453d2d3541253c461c163a4a3646323a2e362946253620461c361a37153711270c3708270417000f 11 2047 4 15 10 1023 16 65535
def nh_17 : Nat → Nat := unpackHintV5 0xba016e1adc05a06b4016802c435706ae015c02b805586ab015602a61d346a38d47028e05007a001391e7204dc2980f3002523c8c69181210a42047c28c0f111e163414670c8bd913321ce626cc27980138000 0x41082559840aba703a60a035612c802050b630a01013640ccacab6cc5280180d82da5aad560b4e6ea7508432316ce 15 32767 6 63
def f_17 : Nat → Nat × Nat := unpackForestF 0x744c6d34514c41343a4c3348243420241d4d1c4d1a4d1a35184d174a174616461546143d124d1235114d11350f4a0f460e460d3d0d250c460a4a0a460a3a0a360946093608460836063705370527043704270417000f 6 10
def ch_17 : Nat → Bool := dagCheckNodeV5 m_17 g_17 ep_17 1 1 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17 nh_17
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV5 m_17 g_17 ep_17 1 1 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) (nh_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17 : treeBlockF 0 43 ch_17 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → ch_17 i = true := fun _ h1 h2 => treeBlockF_at nb_17 h1 h2
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV5 (kn_cons lb_0 (kn_cons lb_1 (kn_cons lb_2 (kn_cons lb_3 (kn_nil))))) rc_17 nc_17 (by decide +kernel)

def m_18 : Nat := 0x33333333
def s_18 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_18 : Nat := 0x1131333
def ep_18 : Nat := 0x12200000000000120020000000000102020000000000000000000000000001101000
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV5 0x8e11c2384708e11c2384708e11c2384618c118228c418630c218421841046084017e2fc1f0bd17a0f05e03b1742e45c0b715f09e0fc1781f01e00b001 0xa524a84ca534a5349c249014a14c9c348c149d349a4c974890348c2490348c24894d71457d356d25844d4c455c354825824d72457e356926784d344554352815774a73466e466946643d2c3540252415624d4e455e35594d354555353c262016534a4f464a46453d2d3541253c461c163a4a3646323a2e362946253620461c361a37153711270c3708270417000f 11 2047 4 15 10 1023 16 65535
def nh_18 : Nat → Nat := unpackHintV5 0xba016e1adc05a06b4016802c435706ae015c02b805586ab015602a61d346a38d47028e05007a001391e7204dc2980f3002523c8c69181210a42047c28c0f111e163414670c8bd913321ce626cc27980138000 0x41082559840aba703a60a035612c802050b630a01013640ccacab6cc5280180d82da5aad560b4e6ea7508432316ce 15 32767 6 63
def f_18 : Nat → Nat × Nat := unpackForestF 0x744c6d34514c41343a4c3348243420241d4d1c4d1a4d1a35184d174a174616461546143d124d1235114d11350f4a0f460e460d3d0d250c460a4a0a460a3a0a360946093608460836063705370527043704270417000f 6 10
def ch_18 : Nat → Bool := dagCheckNodeV5 m_18 g_18 ep_18 1 1 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18 nh_18
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV5 m_18 g_18 ep_18 1 1 43 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) (nh_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 43 ch_18 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 43 → ch_18 i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV5 (kn_cons lb_5 (kn_cons lb_6 (kn_cons lb_7 (kn_cons lb_8 (kn_nil))))) rc_18 nc_18 (by decide +kernel)

def m_19 : Nat := 0xff00ff00
def s_19 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_19 : Nat := 0x1001700
def ep_19 : Nat := 0x16000000000000000000000000000100060000000000010012000000000001001400
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9)]
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV5 0x8e11c2384708e11c2384708e11c230c608c114620c408630c210c1182104200bf17c2f81e8bd0782ec5d0b91720e05c03715f09e0fc1781f01e00b001 0xaa40aa40ab40a418a1409930a1409530a3409c2c994095309a409630903c8c4c81417531892969216041503184294021834172327d3e69325c41382178192411774272426d4e69424c31342164191c1163415e4149323122583e4032542e242253424e3149422d22444e40423c2e1c223a42363231422d32284e2442203e1c321a33153311230c3308230413000f 11 2047 4 15 10 1023 16 65535
def nh_19 : Nat → Nat := unpackHintV5 0xb70d6e02d035a00b10d5c1ab805700ae015c02ac35580ab014f1e903d200a30546028034e869d013a02663cb46930f260248149008e8f171a203c2868501080a10041436fccb9992b21be625c827900138000 0x582041656ce0810609391842d6673aaa6e57035aaad2da12cab6ad20d8c000a51d0400d82928080dd00ce5ac8c204 15 32767 6 63
def f_19 : Nat → Nat × Nat := unpackForestF 0x77406c184f40442c36403230283c204c1d291c291b41193e181917421642154e1542141913411241103e102e0f420e310d420c4e0c420c2e0a420a3209420932084e0842083e0832063305330523043304230413000f 6 10
def ch_19 : Nat → Bool := dagCheckNodeV5 m_19 g_19 ep_19 1 1 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19 nh_19
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV5 m_19 g_19 ep_19 1 1 43 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) (nh_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19 : treeBlockF 0 43 ch_19 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 43 → ch_19 i = true := fun _ h1 h2 => treeBlockF_at nb_19 h1 h2
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV5 (kn_cons lb_3 (kn_cons lb_4 (kn_cons lb_7 (kn_cons lb_9 (kn_nil))))) rc_19 nc_19 (by decide +kernel)

def m_20 : Nat := 0xffff00000000
def s_20 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_20 : Nat := 0x153700000000
def ep_20 : Nat := 0x2200000000000004040000000000001032000000000000150400000000
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_20 : Nat → Nat := fun _ => 0
def f_20 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_20 : Nat → Bool := dagCheckNodeV5 m_20 g_20 ep_20 1 1 bds_20 1 (dagTraceF m_20 s_20 3 f_20) cur_20 nh_20
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV5 m_20 g_20 ep_20 1 1 1 bds_20 (dagTraceF m_20 s_20 3 f_20) (cur_20 0) (nh_20 0) s_20 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20 : treeBlockF 0 1 ch_20 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 1 → ch_20 i = true := fun _ h1 h2 => treeBlockF_at nb_20 h1 h2
theorem lb_20 : LowerBin m_20 s_20 g_20 4 :=
  lowerDagV5 (kn_nil) rc_20 nc_20 (by decide +kernel)

def m_21 : Nat := 0xf000f000f000f0
def s_21 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_21 : Nat := 0x10003000500070
def ep_21 : Nat := 0x40004000000020000000200000000000000000000000000000000000100030000000200010000000500040
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_21 : Nat → Nat := fun _ => 0
def f_21 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_21 : Nat → Bool := dagCheckNodeV5 m_21 g_21 ep_21 1 1 bds_21 1 (dagTraceF m_21 s_21 3 f_21) cur_21 nh_21
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV5 m_21 g_21 ep_21 1 1 1 bds_21 (dagTraceF m_21 s_21 3 f_21) (cur_21 0) (nh_21 0) s_21 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21 : treeBlockF 0 1 ch_21 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 1 → ch_21 i = true := fun _ h1 h2 => treeBlockF_at nb_21 h1 h2
theorem lb_21 : LowerBin m_21 s_21 g_21 4 :=
  lowerDagV5 (kn_nil) rc_21 nc_21 (by decide +kernel)

def m_22 : Nat := 0xff00ff00000000
def s_22 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_22 : Nat := 0x15003700000000
def ep_22 : Nat := 0x22000000000000000000000000000400040000000000100032000000000015000400000000
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_22 : Nat → Nat := fun _ => 0
def f_22 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_22 : Nat → Bool := dagCheckNodeV5 m_22 g_22 ep_22 1 1 bds_22 1 (dagTraceF m_22 s_22 3 f_22) cur_22 nh_22
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV5 m_22 g_22 ep_22 1 1 1 bds_22 (dagTraceF m_22 s_22 3 f_22) (cur_22 0) (nh_22 0) s_22 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 1 ch_22 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 1 → ch_22 i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin m_22 s_22 g_22 4 :=
  lowerDagV5 (kn_nil) rc_22 nc_22 (by decide +kernel)

def m_23 : Nat := 0xc0c0c0c0c0c0c0c
def s_23 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_23 : Nat := 0x40404000c040c
def ep_23 : Nat := 0x80008000004000000040000040000000c0008000000000000000000000000000000000004040400000400
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_23 : Nat → Nat := fun _ => 0
def f_23 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_23 : Nat → Bool := dagCheckNodeV5 m_23 g_23 ep_23 1 1 bds_23 1 (dagTraceF m_23 s_23 3 f_23) cur_23 nh_23
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV5 m_23 g_23 ep_23 1 1 1 bds_23 (dagTraceF m_23 s_23 3 f_23) (cur_23 0) (nh_23 0) s_23 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23 : treeBlockF 0 1 ch_23 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 1 → ch_23 i = true := fun _ h1 h2 => treeBlockF_at nb_23 h1 h2
theorem lb_23 : LowerBin m_23 s_23 g_23 4 :=
  lowerDagV5 (kn_nil) rc_23 nc_23 (by decide +kernel)

def m_24 : Nat := 0xf0f00000f0f0000
def s_24 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_24 : Nat := 0x1050000010f0000
def ep_24 : Nat := 0xa0000000000000000000000040000000e0000000000000000000001000000010000000105000001000000
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_24 : Nat → Nat := fun _ => 0
def f_24 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_24 : Nat → Bool := dagCheckNodeV5 m_24 g_24 ep_24 1 1 bds_24 1 (dagTraceF m_24 s_24 3 f_24) cur_24 nh_24
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV5 m_24 g_24 ep_24 1 1 1 bds_24 (dagTraceF m_24 s_24 3 f_24) (cur_24 0) (nh_24 0) s_24 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 1 ch_24 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 1 → ch_24 i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 4 :=
  lowerDagV5 (kn_nil) rc_24 nc_24 (by decide +kernel)

def m_25 : Nat := 0xf0f0f0f00000000
def s_25 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_25 : Nat := 0x105050700000000
def ep_25 : Nat := 0x402000000000004000200000000000000000000000001000002000000000105050400000000
def bds_25 : List (Nat × List Nat × Nat × Nat) := []
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV5 0x8608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608608607e47647607606e46646225e25c15a15a05a05244a44624224013e13a2362341321038001 0x3f531f280f44c78203b4a1d248e428701237931b480d44c6820334f19268c418600a2f0a17048b418580a2b4815c68aa4c5320285313a80983c4a1a240b1184889284292200b0f84878203c9a1d4f0e2686c3c341a19040ca48623f2f1d968dcac66513f269d924dc8a66412f1e958e49c6a46303f161d8a0dc4866202f0e158609c2846101f060d8205c0826000f 12 4095 5 31 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV5 0x0 0x0 1 1 1 1 1 1 8 255
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 64)) (cc_25_0 p) (Nat.blt p 64)
def hc_25_0 : Nat → Nat := unpackHintV5 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a2a0a0a0a0a0a0a0a0a0a0a0a09a98989898928a827a726a625a524a4240403a322a221a1210100a0200000000 0x0 8 255 2 3
def hc_25_1 : Nat → Nat := unpackHintV5 0x0 0x0 1 1 1 1
def nh_25 : Nat → Nat := fun p => Bool.rec (hc_25_1 (Nat.sub p 64)) (hc_25_0 p) (Nat.blt p 64)
def f_25 : Nat → Nat × Nat := unpackForestF 0x2ea617500b8985c402c9416490b050582427261390098984c40249e124d090304814221411090803040141d1a0b9305c802d4c16a00a0f05068282c1412094a04a48202c1012064d02a781534081e040d01248063f031d818dc0c66053f029d814dc0a66052f02958149c0a46043f021d810dc0866042f02158109c0846041f020d8105c0826000f 7 10
def ch_25 : Nat → Bool := dagCheckNodeV5 m_25 g_25 ep_25 1 1 bds_25 64 (dagTraceF m_25 s_25 5 f_25) cur_25 nh_25
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV5 m_25 g_25 ep_25 1 1 64 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) (nh_25 0) s_25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 64 ch_25 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 64 → ch_25 i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV5 (kn_nil) rc_25 nc_25 (by decide +kernel)

def m_26 : Nat := 0x4444444444444444
def s_26 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_26 : Nat := 0x4040400440444
def ep_26 : Nat := 0x40004000000400000004000004000000440040000404040000040000000000000000000000000000000000
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_26 : Nat → Nat := fun _ => 0
def f_26 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_26 : Nat → Bool := dagCheckNodeV5 m_26 g_26 ep_26 1 1 bds_26 1 (dagTraceF m_26 s_26 3 f_26) cur_26 nh_26
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV5 m_26 g_26 ep_26 1 1 1 bds_26 (dagTraceF m_26 s_26 3 f_26) (cur_26 0) (nh_26 0) s_26 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 ch_26 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → ch_26 i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 4 :=
  lowerDagV5 (kn_nil) rc_26 nc_26 (by decide +kernel)

def m_27 : Nat := 0x5050505050505050
def s_27 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_27 : Nat := 0x10101000501050
def ep_27 : Nat := 0x40004000001000000010000010000000500040000000000000000000101010000010000000000000000000
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV5 0x9 0xf 2 3 1 1 4 15 5 31
def nh_27 : Nat → Nat := fun _ => 0
def f_27 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def ch_27 : Nat → Bool := dagCheckNodeV5 m_27 g_27 ep_27 1 1 bds_27 1 (dagTraceF m_27 s_27 3 f_27) cur_27 nh_27
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV5 m_27 g_27 ep_27 1 1 1 bds_27 (dagTraceF m_27 s_27 3 f_27) (cur_27 0) (nh_27 0) s_27 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 1 ch_27 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 1 → ch_27 i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 4 :=
  lowerDagV5 (kn_nil) rc_27 nc_27 (by decide +kernel)

def m_28 : Nat := 0xffffffff
def s_28 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_28 : Nat := 0x15f177f
def ep_28 : Nat := 0x162000000000005e006800000000010a060800000000010012200000000001501440
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_17, s_17, 7, g_17), (m_18, s_18, 7, g_18), (m_19, s_19, 7, g_19)]
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV5 0x87410d8a19142a485030a020f2bfd17f04fd09f433e237b86f701e92bd207986f209de33b2573d4e781ce0b9827246e30dc12b7a46f02dd09ba036866d00da01b4036426c80d711aa235406a80d409a80331060acb5dd54ba6fd486c88c0fbb1d5134725e54ab8925920a036584fe87f00a6c0a540198001 0xa345b51629a889151804ca1a454d4a82841111704ca08544d0a1254195400aa9284e48c2127edb93e6d89eb624f0b12665093b0dc9d06d4e436238195380c49805d4b82e2521552409c9104246c12a20091378cc991504da352581b9358a49a25f4cd2ba6493531268878264c132a5e9551a04c971554b4a2a5849d2b4da8e2654a92ea529551904c9404c49c1324c091252be9215748d2fa4495d210b89005447c1323c0911d6d48e36646d332341b9190cc8c45b45e29a2c97d154b68a25744d29a2493d114868815643c211f80d90c2a07d83642ca1208139000848515240c2f1fe1490d6a08726c424a1204138fe08486c64420a9202178fd0a48306641ca820a1990c8a485b5f429ada12d5d086a683b414191fa0a8cd044be81a5b4092ba0294d006be7fb5b3f9ab9fad4cfc8b67dc533da291ecd34cd47a7d2393e51a9888c4a429a5113d3e09a92e4bc8c24e7b839148188900ac3c0461401b3da2d1ecd34eb4b67025732d1e9ea8ecf447279a373c91a9828c4b22ae5013d3c49b9e04d49625e45927180209de0e44f0622382b0ec1184e06ce58bc6ac5d3b9a4996d04ea4b674a5a3a12c9be958d54a26fa4639d229908ccbb2ba569572b0aa914534ed28a4f93f3b0248801045f0661d0230980d9d714cea6be74b5e3a1ae9bcd54d26a473a563792a9cc938c448472a3e3491e93c53c9527a409372009a9244b4e424a38053178219c60a4310421281b37a2f1a7174cd6b271353385a89c0d0cdf4bc6b25d37d271bc924da4866ca42361209ae900c74666e95d21caa974534ab28a4e93f250968fe494420b26e05336c288de10c5d0661c8230900d9aad74d26b46d357365ab1b0d54d76a86b25e3552e9a8938c148469a3e3491e95455c9c29e3f137240969a249cd024a2e04333c1485c084230366735e335ad198d58cb6a46034d3012096e57ca92ae4d94d2109e9944d4790b6370533241c87c0c4220366435f31dab980d34c64be62a5e3112d18695cc24ac60a523012696c57ca82ae3e9372389697e49cbe24a3c05b1b4298b6104bd052160210840d978d24a06825da5d2e92a914934b94925c2452412096e8fcb64665395629ca316a1241a0822d0331181587008ca26b25a3532cda8964d0cb14be5825d2492c90e954af4a6572512b527958934ab48a552432a51f9508cca72bc5394e0702c94c14ca50a2360431641988a0ac370465245a28daf144d68a16ac5035227d2f93c96c9d4ae4e25326d269088f49a4724ca35239188ee16c6b0a62c0412601c8300c4440561b02325e2d92d14c956b44a35624d2f124968914ac4825223d2711c9087c26c3e1261d82d8d414c57086468290501091916c8b8a64535e225ad910d68876ac43353215a9108d3883686413422052d9009687f4ac3f2531f5218f84f87c25c3a85b1a4298ac10c160723d8331e81886a08c7969e3c3431dd278ec8fc7546e30952080950e8138520843983e1081d0e40d8310640e02a1c4130c2074706b637b571b9a78dad0c6c4ae35a4f1a91f8d28dc612b42a9421a02709e1086707e3303e1001d0ca0dc6406c17032068150c609c6204c3081d182290bed7c5e6b62eb57171a98b6d045a4be2ca57161268ae8fc5646e2a9520d09903e4a8540be2985e1482d0a215c500ac278521381f89a0f83e0742603712c1b0580c818054250271241309116c478a62325f1152b88893c292640f12a10c2f084168410ac200520fc2707c108160541e8260a40e87916c3b8a61d35f0e5ab87097c374ae1b24f0d51b868508292741985f0c82f062168300ae178560b82905a1382c0840a02a0ac138540982903a1445b09e2984cd7c256b61235708da9844d3c216861015a07ca103c4e81d0bc0e05a06c2b0341481909c0c04205c1f02c0e81506c0a03204da5824d0c1149e0824b03d2381c90c0d47e0623302ca781451c0927e0412f01c9380c12c050860203300c1580408c010360001f 15 32767 5 31 11 2047 21 2097151
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV5 0x9d827229c825ea97825a2958a54194864c3920a461918242290064008f0a3448c0a2c288960117f09f637c0de657981dc57229c806f19a6b642d61854214464d210d44018f083250bc62b9ca4529008eb220c7c61b9c64513ac4830d2818e05081020384083018404101000400100002 0x40f1aa064dd02c6a8123140714a026d4f5962678a94021b9e70c50005e668293fe915f704cff2357d8133fad15fa0bcfe4617e42f3f6139fa25efc9277e092beed3df6686fa8347d122bae099f346acc9507c81a3ac099f16daf103e7c1a2b30541972a4f305e608293bc115ef06af74697b6343d9185962a4f59427942f302149ea09cf484d7a0263b6115e7084f203d7841e3ba0d5da04ae782479897bca49de448af1a35764133c455de126af012577d26bb6915de47aeea35760133b8d29db68ced246764273b0119d769eeb34375527ba890dd347ee923b7451bba08cdcf26cca84273922b508fda446e9a9324309530a151ca6aada2657352ab589350b254c506561032398155cb0a88002a57013394d99ab4bad02457251aa144a96f08ab40447201ab8e0d0ff054ad82671a3137ed41c54dad12656e92eb66955aa49ad3a3d67d1ab8858909254e186e70836b821b1700cae00626502eb20171890aabe03d5d81e2dc0d4fe054ad0266fe32352975be46a8412a6f41ab780d0fd054ac8266e12fb6495dbb46acc95241c952ce111ba6cadcb556e1a0a684c9870cadb8555d41f2460c9b68c4dab6d689b2b68d75b36aad93416c4b12664c9b00dcd786d6b8362ca195ad0c4c905d63c2e30c1557407c9103258812aa0091ac6bed5b5b6a9abb52d4d982a4991326a2b134f199a66cccb962634373041896c08ad2835692b13471a9a28ccd0c51681b533ed99962c4cf142630373021899d09cce04d66c262c61159a084bd03d5cc1e2d60d56104aa7824665a0b309359747ecb23765493306151946cac9b5564932b229557807cb5036580133209558f2aac714563497b1849d8b6dab8365629aeb12d55884dab2a6561d2eb0c9557707cb483657c1330ad018449ac18406091fb028dd80078bf8345f8132fa0917c8ccbdb665e922af28d5780dcbb866578132ecd59752beba1575cc9aae4495718d4b84665bdb52dcd996d49ab1a455b11ead68d56a0dcb4866574132d09696748098820599b52cad9964694b1b46589332c2919600dcaf866578272ba1195c6beadb5b569abab2d4d584beaba5b5592baaa94d5447ea9a3b5491baa28cd502aca793653922a8c0994d48aa282652027298d894b0dca384e52a33292515482bea3957 14 16383 5 31 11 2047 21 2097151
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV5 0xb15578abc15e0ad15682b03561a62d3027153809a14a1a3cb0aa840c185fc8fa27d03d0da62d205f52f817c0be05f02e89740b43571a9153889c04e026092088e1422a1010048004001f84f827c03e01f00ec65512a012187ca38312508844400ea0700304088002 0x4c497e614b73025797d29c74559fe0b6f98536ec20cbc0ae5d0472ca5f8e52bc50901ba066dc8339701ccb69965a4aadc04196414a46086554db28a619312ec8e906584731fa318e030b6c10657072d683194936cac8e6556c32a3499191946e186530929f821949a9c8a8c9f10a6da8334f810ca31864969d223429412747e90a360c2a60394f418c9e0a53804325b5493a3649b17a4c6a71a8536d019c96901b30672536e925314900e6478c52336e915b6488d8a434dd2126d905364809963f4c51f25d8f52e4789563b24d1d1246c820c720a5220431c4618ddb6c6cd86356bad89424f099468139ad0851983e4e0192940ad37046d60418c01ca000c5ab0a3178493fc20c62942322d8d50418b81c9fc0c6316c8d48518b4249fa105fd0b6f80538c1afc5ed6e2e6af16b538b024c56d1a2a48cd40518a424b0410628480d383369819c50d52156c313b4989824c36da6186d10a361845a8c4ad2a2469311b48889a341ad06214951024887d2343c51a1d288d205187024b021061bac3084528692f3dc186050830c82986228c0ed0ded0a2d18434d819c2ed42160a0d1033856b4c295860f8a509a5e835293f81a5ec0c30204184814bce086086a908d628423541f18a0a6d50726e83531342146030830602966810c169320a68704a3e68021c040ce08480cf833 13 8191 5 31 11 2047 21 2097151
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV5 0xde7b4b686c1d63ac349672ce190f09dc5b815d66d4b2961286504919031c630c4288108a08c1078aec5d83a1722d8d8ab015e2b8568a2b440845082104027c4cb190302600c01802c45089893020634c6808510014c28005 0x2936a14aa6ca50365271929206948b48a4092a9c0ad440471623f8991bd165162126b47925958abc404d68e24b4694d888a2d144d62b25b0f925a3126c449168b47345235878935128fe8847743a37a1919c3a499ce0834283ba1019a9a0ad4304714a3f8711bb9a0ce834893e2549ed224f495274480e50339d1aa504495c90873ca509fc30b8c10681072e0031a009ace8d32744791913e71419a1c0667f8c33ab50710a14fc139c00853e8269f1364f69727a4b93cb439e127cee93a7649b1893f8a096ce649e7224b3a8436fc19a1a06e746a93a3549ce324e4d527149f382436f821cde0ae6e047369457fc2dbe814e5c4bf242579b12a47c5966b2ab321258f4aacd45160624f3496d900b2cb65763c2ab319259a092cce4926605132b6a901b34c89ba634cd1d966 11 2047 4 15 11 2047 21 2097151
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV5 0xaf2aaa4e90a42899ea719a653942348c2308a61a8461082601801f97e1f87e1f87c5e974dd0741c269199645825ad5a54534489123ece3364d82b8931ec6318059144420c8300c0290a0280681102401 0x5864caca08b5f03eaf419590582a604964b6cb21b0546092c10655a86cb1c2658c1b2bf0d962a45b102254409ac36d96116cb0436540092b30495a86cab41258117abf6d155024ac81257c9b2bb0495eb6caf036574092bb2bd5d156ae4a7d7052eb728f5b143ad03656a1b2b30b959054ad134566592ad2a95516cac8aa562512b049157a44ab8a2544142ac4d156954ab1b654a992ab8c154a50aa8b6552d92a44c95415ca842854e97aa64a552949a90a0d4614aa006551452a8526d4055a9d2654c83ea541953850a9809d49842a7c2a53c0d29c6a14ea6ca72325360d29a4d94c250a64b6530d92970a94b034 10 1023 3 7 11 2047 21 2097151
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV5 0x8428047e27c27b17927547326d66b26836536416316126105f25e15e05d15b25a15a05a05915725615425225024d34b24834624243e43863443223022c42842622422041c41480c80c00b10b00b00b00b00b00b00b00a1091054023020020002 0x31c27d8d936c6897e324af1824f8b923c582e624153060d98a05cbe8125fe132e40498b364c55aa628993064a989b6cc49aa62297b102bb85155c3ca6e1a5170824b87b64c39aa614d930d6a98626cc2dad614d5b0947d84256c143660e9b3060d98205cc0c2a5c0092f904982b68c1132606952fe0d98136cc04365f6133008d17f84cbf42e5f8152fa0797c834bf9345fa592ec2a97416cbf0aa5f6922fa28972134b80a65f24d2f84b17ba54b68b25ec552f54717a234b48a25e64d2f06a17926cbc5305a8592d92a968934bc2325de8e2ee46976934bad345d8552eb6d96c264ba9b65d2d82e74a17416cb9db25ae992e629972944b8d245c84d2e369968244b8a345c3182df4617014cb7da259e912de2d96e964b71a95b6976d44ab6d24db6522db0526d72836b052b55ad5a8d5ad36836925ab452b5a04a6cf24367032b341259a512b104962950b302655e112ae0496593dabc9ad88102c92c153824 12 4095 4 15 11 2047 21 2097151
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV5 0xf53c9e978bdeb6ada368d6b2ec4ef4b52c2b02c0a9292a26819ca629825290a40891f6751c26ad8c5e9785e15c529334c130450fb3a8da344c22587b1c46212c41100320a42808420080200640300000 0x3568c9aa83cbb81a5da093548c9a9b54cfca6ea44b6ee24b4d81ad252b66054b51275a806cc3c1e69e1b30e079a4160b7012696d02c32619286cd382a57a0c2db049a386cd342a5b40934c0d9a305cc341e5b20934b8d9a536cd251a68a1b3488c16b024d1d26e8c9174546361022c04366880f3430a9a1034d01a86829b3408c99f834cf8366461733d0d99105ccea346791633b4a99a04cceab065c5831e0c18584cce41a5aa093380d99085cc281e5a8093352a169824ccc2666e0d2d20499b06cc7c2e6640f2d10499ac50b389266914b334b599256cb0296621b2ff09998235cbc9a65649b2e8d19694cca4926581332b6839524dca49b62c0f3040698306cc541e5fa093010d976024ca22f64e577212ab92145c8c96e3e497268bd92a5dc852ae48917236c991264c85b2640d631f4c98983cc481e6060d2e80497e024c701263d1a31d0998d824 10 1023 3 7 11 2047 21 2097151
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV5 0xe43c8390720e41c8390720e23c4380ec4d27a0738e70ca5852f95c3b81702d8d92b21606b8d52a834c698521a4144680cf19a528e41471869086104027c4ecdc1b265e6b49682854e2949282053c4618b11512a03d86180c 0x6fe0937f269b8024cc0a86fc0f36e069b6824df496edc4972f081bb03cdf02e6f45436604997152ddc2f63c14b7b06bbc950d94126f51a3798c1b1124cb4216f017374099bbb68dc8126e81336c049bb36cdd51f6d209371049b984cdd0266e40f371069b9a48dc8a26d84d369299b8934dc0a26de8e36e469b6934cac286541436b491b6134dada66c89136a8a1b4230da4a66d0d1363489b395cd99acecad4764253b1921ca4216c40cb3b46db094ab14995ee152f6049a6955d80a6dee5174327b4f81ac18365e80d2f3049a114dcdc9aebe4b6f424b4f01ad6da86bc583414994e928bc83664e173100794a828d7a306b2d43584817915dd74aaea05374c28b9f12dcd892eaed43060d9ae024d6e296b4d7b4049bab235d64a95384ab580bdab852d501aea60d29305578026 11 2047 4 15 11 2047 21 2097151
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV5 0x8c62988612799d9745c26e5b16c1a964d7b5e1785a961581605816058160581605815954549505394a8fe3c4e2364d12d0b02c0b0288a02808b1e8711a45a1605814442100390c422064110240100000 0x73c4939f8bdce924e78ae73a5539c6a5cda5ee692973252798283a4831e5db6690542c9261ca83cb20a072d5b3956d9a0831e5014d2a08740083c9839a4c18f26d43944d9c9c64cf020f0ad3391289c923ee409a7224e390269c6a59e2928f129078f27dc7132cec20f171a3888c1c6954e15a46e81338c48d9d051e2c24e3c107878c1c5154e223470f183892a9c4560e193670f583866d1c2a4ce1014706d3383685c0831e0936704da37a2c1c006cde4b066a54381699c0368 10 1023 3 7 11 2047 21 2097151
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV5 0x88620882208820b821e5749bb6e1b865589605795c5705c1625815956158561514ed2a4690a3ccdb344d0340d0340d0324c8304b22a4a12649124090240821e4781e0781e06314834088200801904402 0x1d9a50d6c20f740e757063dca3bee119f6e0efb6067ad023ed4a7f6851f59285d984ed5c217648ffb1467ab033ec015f5e08fb26c9d8c64ec23275f193a14b9d6924eac9275cdb3ae4d1cf164eb4aa7565b39d2a9d6268eb4aa758db3992c9d4a50eacb6754183a96c9cc164ea0146a2543a76d9d336ce912074e8e3a16d95a86ce991c744d43a58a3cb051e96b6748db3a26c1ce124e91b0736493a348ba5831e5c14d7a087a28c1cd124d2818f429b3a14d9d0028 10 1023 3 7 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV5 0x9c9694949190908d8c8c8c8c8c8c8c898584817d7c767474747474746e6c696868686561606060606060605d59585852504d493f362e261b0f09080808050401 0x794113c9049e4a5cf252e78c103c5081e3954f2128791143c72b9e3244f14a2788173c3069e1b54f081a784d5385491df944ef89a782923c1699c8934efc9277c53390249e0248e3c92780d33bf249de230ef8a677a103bc689c7134eec146c2543ba6a1af150 8 255 2 3 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV5 0x90909090909090909090909090877b787571706d6c69685f5c565451504d4c43403a35343431302d292828252421201d1918181514141414140e060401000000 0xf6b50f4654f3a34f6a50f6634f6134f6754f6354f5954f5e50f5f50f595cf5534f5654f4154f4d34f5240f5350f4954f4d3cf4a34f3534f3c50f4550f4134f3f50f3040f3950f3554f3340f2c40f1844f1424f2d3df1935f1014 8 255 2 3 10 1023 20 1048575
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV5 0x8912241810204080f5cb870e192a50a129e3864c183060c183054a141c306091020284081020408102040810204020000000000000000000 0x1f083cf30927c2513df269ef124f8096fbe497dd029efa34f789a7ba0f3dc8b9ee034f6c127b6d63db6b1e525c 7 127 2 3 11 2047 21 2097151
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV5 0x84201802008020080200802008020080200802007c5e1781d1705c0689a0681a0681a0681a0681a0681a06458158951505223cce13806814450140501405014050140410c4300c021080200802004401 0xf8040f7c40f7840fb134fb640fb740fb13cfaa40fa034f9c4cfac44f9434f9e4cf9834fa824fa43cf6434f6024fa754fa342f9e4ef9a42f893df912df6525f9442f0c1af9354f8c5cf3c24f8d24f8834f8b54 10 1023 4 15 10 1023 20 1048575
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV5 0xe6650842108421084210841ac4880000000000000000000000000000000000000000000000000000 0xfc230fc63cfc030fbe54fba50fbe5cfb850 5 31 2 3 10 1023 20 1048575
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV5 0xeeeeeeeeeeeeeeeeeeeeeeeedba9875432222222222222222210 0xfc934fca40fc934fca40fc934fca40fc634 4 15 1 1 10 1023 20 1048575
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_15 (Nat.sub p 960)) (cc_28_14 (Nat.sub p 896)) (Nat.blt p 960)) (Bool.rec (cc_28_13 (Nat.sub p 832)) (cc_28_12 (Nat.sub p 768)) (Nat.blt p 832)) (Nat.blt p 896)) (Bool.rec (Bool.rec (cc_28_11 (Nat.sub p 704)) (cc_28_10 (Nat.sub p 640)) (Nat.blt p 704)) (Bool.rec (cc_28_9 (Nat.sub p 576)) (cc_28_8 (Nat.sub p 512)) (Nat.blt p 576)) (Nat.blt p 640)) (Nat.blt p 768)) (Bool.rec (Bool.rec (Bool.rec (cc_28_7 (Nat.sub p 448)) (cc_28_6 (Nat.sub p 384)) (Nat.blt p 448)) (Bool.rec (cc_28_5 (Nat.sub p 320)) (cc_28_4 (Nat.sub p 256)) (Nat.blt p 320)) (Nat.blt p 384)) (Bool.rec (Bool.rec (cc_28_3 (Nat.sub p 192)) (cc_28_2 (Nat.sub p 128)) (Nat.blt p 192)) (Bool.rec (cc_28_1 (Nat.sub p 64)) (cc_28_0 p) (Nat.blt p 64)) (Nat.blt p 128)) (Nat.blt p 256)) (Nat.blt p 512)
def hc_28_0 : Nat → Nat := unpackHintV5 0xe4899dc2a33b7985e6e0496d9b929ae02bb50a5b6818feccd9ad94c27b15a9f619c8cbfe9a97a42caeb8485acd52b2c9695f034ab464d55589aa58a9544f3127c46d4dfcc698c19d2b133a420a146e0b08a59b50e831a06ab33da99675bacce383f9b469533d15e647994c2a3297ae532d60fe561a54a1457935e6524ad0846498885a378fd66f1d612637e170678420c2c6216550227e26447b4087f4810d853216da182673a03d47d05910c0781d003f5880003f000000 0x551e1e5951c71c7551d871e5555554751d5455b4551d4354755575eaaaa21ea261ea6aa2870c70c70c70eaaa87aaaaaa8a8aaaa1ad0f418753d0d5110f4ac3db1553cb55693cb54133cf4f01ac108700c04000f0ac01540283c004cf3c3c04f0ab0207031c1e000f20ac008f8b807878a8f47408a1e1c31c31c787228f281c026c3e2e01e1ea013c0721c03ac09c00070ac006c00a1b00b2c039e70c1c30cf4f4787a1c700303adf25c5d77c1c72b6e9b6e86db6c2cb00e76e79c31c74f1151d8750eb54f5511475acb3db2d553d355693d355433e70d1c1c4f1d870ea83aae3c8aaab9b8f8f8383a0e1ea3cf4f4f8f9a3da79d3cf3d8f3e5d5d6a3d1cf1d757574f2e3e2d3e2cf2cf8d54f8f3e478b3d73e3403c4f20a00300003c82b28009b3e2e09e880002c010b0080020702e2e00000c02cb2cba780000000002c00003cf0a2a86db0f3cf3ea80088888a6e9a8b9020ea6eaaa3d3d3cf0aa0c322a8f28ac02a28f8f81baaa8f2db4f2db43db3cf001b1e8a6c8f8f9b6db0db6db0c6db6db1b3cf6e6db8171c175c1705c3c5c885c5c0002a800b2cb2ea800002c000001002c8c0803270000154f5153d153e3e595564749e7553d5434f58f3e555554545555555aa559e755aa555555554556d455943675555413cf4aa73cfaa8faaac8aa8f8fa83830eaaa873cf1e1e1e1e1b6c4f2cf2d80c31c7a9c39e70e70cf3cf0e831eaa97979f3e5e8787a071e175e0d7835cf3cf3eaaa871c71c71c71eaaaaaa1eaaeaaaaaaaaea87aa7c6b44d061d57436d5d540d1575d4ac4c5db1555572d0c354f5cf05301ac108700e7001005c031702b130055005d7030c03d73c04c0530ab00707031c001700c0702b0700005d7030c02cb871e0072ae07993426e0db9baa29780e8ac1c6db0b2eaaa975e0c3a821e9347408871c31c70c31c71c7071c71c0d76db7c71c72b071c30c71c71c30c75d71b6c2cb871e01c702044c8039c02005c0302b07002cbaa005d7030c000716c56ad51d1d0c7575503451c756b472d72d555573d0c3561c7951d5ab16c59439d5d55915740d5ad1cb5cb55aa555d7430d5547175c1b6c5d75d7036c5c35c36c36c300eb5c30c035c35c35c35c0030c5d7175c5c7075c0cad700c300c303275d35d4d535d3670e70d9c34d7670e70c32d70d72d0d32c32c38d0cf5c35cf557575db50c35d1d71d0c35eb575d0d32d0c30d78d5d75d71e1e1e1e1c31c31c31c3831e0d70d70d70d7a0eb1c30eaa871e6c7971e1c7830e0eac7a0c3a0c383a71c000010b000020702cb2cb000c0030300c30c30c30c300ac00009c00000b0000175c1b6c5d75d7036c5c35c36c36c3001717171703030c30d7572d72d757971d71d7805d75c30d70cb0d0c30d1b5c0c70e0c30e1b6c5d70c30c300030c30c0c30c30c30c300c300c300c0303030303030300002cb2cb002c32c39c39c3000000b000000402c0801c09c0155155d1555564750c30c3550d4434350c30c3555554545555555559c39c3559c39c355555555455b455951d59d54f3cf3eaaaa2a6e26a2e6a0c30c30c30c3aa0e88383aaaaa8faaaeaa2a9e8aaa5d75d71e1e1e1e1c31c31c31c3831e97979797aa83831c1c71db1c1d1c71cb1d0c30ea1d71d75c3036c30c303432c30c347878787830c70c30c30c30c30c30c38a830c30e8383838380c380c3a0e8383833cf3cfaaaa9c39c33c33c3aaaaaa8faaaaa8a9b89a8b9aa9ea8b8e3acb8d2e38d8cb6db2d2cb52cb4b6db2d2cb8d4b9cb676db5b4b555f57d556c8d2e38eb238d8c12cb409c4b2d279c9e79c006311f07c009c0b2c232cb8cac7071cb1c1c079c7271cb1c71c71c007c1f02c070073db3eb6e3e3e6cfa33e3a6db6db3cf6e6e9b9dba79ba3eaa9fa7ea6db8e31c78e36db1c76c78c71c79c71e76c76c71e31c71c71df7c71df7db6df8df7c71c77c70b2c23e2e0b232e32270b2e7a789e727000b0887c1f0273d3d3d3d631cf1cf3e38eb1e3478e31c7473e351e71d9c71c71d5557d5f51d3d473d3da68cf8e3ad58e8e39e74f3da799e767558d5997d5f567279c2cb08cb2e306db06db0b2db9e7adb276e79cb2db9db9db001f07c0b009c6db9e78e36db8e36db6db6db8e36e76db9db9e7ae76e36e76e76df7db6df7db6df8df7df6e77db4d4e3535358e7534e354d3674e74d38e3ad38d9d38e39d39d3558d57d5f559d4cf3c7878787878787a31e3a9e79c79c79c73c71e79eb1e9c79ea3eaa9fa7ea7878e31c71e38c78c71c78c71e79e71e71e71e31c79c71e71e79eb7df7e37df7c71df7c71c79df1c6d706db175c6db175db6db1f7eb1f05c5c5c5c5c7d71f7c5e3235c5c5c9d7179c7c2cb00b2c9c2cb9e79c7c1f7eb1f2c5c5c5c5c5c7df2c8cb8c09e709c7d78d5d578d7679d5d78d9e75f5d5d7d8d7df7d7d757575f5d57df59e759d7e35d71e1e1e1e1c71d71e1c7a5e5e5e5e7dfae7e979f1e1e1e1e3a31e7dfa71e1e79f3cfa3e3e9e73cf9e9e97979f3e5e7e9f7eb9797a3e8cf8e9f7e79ea79f5d75d79c39c39c35c39c39c30d70df5c37d70d70d70df5c37dfac37c39c35c35c35e30e35c35c35c37df0df9e38e38e79e38e79e77df7e37df7df7e7 23 8388607 9 511
def hc_28_1 : Nat → Nat := unpackHintV5 0xd231499f528b326626498dac32b0580d2c2f6e565d28dab7597d66443ac0e5d56b4b4aa11ad4db33a9224a50e8ae9ee17939125a6844f4b5cd693e16d1fd3fa3286945388c8721a909c241fe6a93e989a780a94e9f311c945537acbe6c617cd0e3f197852319caa5fc9b8b694815f0712a28dc4fd24095b4f920a562294c041f19c7e62c0e38ca1b3c9a33c958619300b825813dd9424a18c40746875e580d64ac17d17c27343840c6d06b0b4090a2c0b63580ba590000ba 0x1b1c1cb1cfa1e1c7878f8f879ba6ea1ea831e22aa1c72d2c761e87ab1e9b878793aa87aae0c7a99aa8f3cf3c71c71c71c71ea87aaa1eaeaaaa1e7eaaeaaaaaaaaa871c75c71c30ea0e0eb7df871c71e1c71c71db6cf3e8831ea1c31c75d75d71e1e1e1e9c39c35c35c3831e9f5e5d7975e5d7a1e1e835e7c35c5d75db5c5d5cb5cb5d80c31c7a8a5df0c31c71c5b15ab54b574356b4b115d555415cf415871e1d71d2d5ab16c594356b4b5157415d555aa415d74151d71d2d5c5b155d943ad52d6b4b5115d555d355415d34153c71cf0d76c34b9b26c62da83aea6eab9b226ea3cf6eaa0971e0a836db0e6c6db6db04b2d6db0c3a8383adbab9b17176dba3cf6c075c71c1b5d7871e0db6c37db0000000100154081c0015400c5c1b6c000000000000170000002a80000402c08003cf3cfaa00300000000000000000000002c04000787807001c71c7070003871e0000000000001c000005d7000000b01007020006c35c36c36c305c00000000000002b8262d06c9b836e00ac2c000b0b222071b020b4b4b00806c36c31b6db00006c2e202c2c81c1c6c012c56ad52d2d0d4b5ad4455552cf55412cf421c7872c74b56ac4b1650d4b5ad5445556a95412d01cb1d2c30b4b66e1b0030ac0002b0b0c0c0b0b01c0c6c04b12c54b650eb54b4b5ad54455552d355412d340f1c72c32e70d2e6c9b18b6a0ebaa79baae22a3cfaa87aa821e00e79c39b1b6c12cb5b6c30ea0e0eb9b6eadf7c17175e8f3c701c70871c7839c79e70db6c140152c000b2c552d564750b2c552d5434b59e7001450505111108b0062d0a0e00ac2c0000b0b008081e7000b2c0a0aa2e0a8709a8b9009c3cb2cfaaaa0ea00288f28a0a0a22004b2d02cb00c300ac2c0000b0b2280007000b2c0a1c701d1cb1c71d08701e2c71e001c7071c71c71c70c71c70e1c71c78002c5c071c075c8725c1c1c012cb680b2e7000ac2c0000b0b003030c0001b0b2c1b6c2cb00c36db04b2cb2d871e00db09c32cb2c39c39e70c006c6c1f2c5c5c5c175c175c0d7035c0000b2cb2c00b2cb2db6db6c0ac002c00000ac000001b007c0000800000279c0000007c0000000040005f15554100050b5c2ac0a00c2c005c102c00f00000140021c7871c2c0ab8a998b9740fa0e8b0b8a8a5e1a1b6c0aaaaa5a51c78ba8cb5d2d4008a830e37c57175cb2c2cb1f3cf7c751c751b6db021c71e1c72cb002a0402c082c0c00b0081002c000aa005001c70baa4546679ea9555555591547d5555555951557d55540004b0020b03ac09e72c01002c2c0270006c0051b00071c39e70c2c30e32d74b50a8c00c0eb9e37c57175cb2c2cb1f7e77db56db51b6db0071c39db9e70cb2d15165670e70d579c39c35551547d555675555b51557d551d436b55553ea21a8b66a73e0ebaa7a3eaa8628f9e6dbaaa87aa961e50e79c38f8c12e35cb5a0c39e3a8383adf8f3e7df15c5d73cf9df6dba1d471d61c71e0e71e79c33cf04b00b2c4b2cb42cb12cb2d9e7152c2cb2cb8c2cf0b0b2c2cb02d2cb2d7005d5d5d5d0b4b2cb5e300400140082d00c4b002c1002c40175c14005b059d440040010b0000081c12cb400003012cb679c00000000000001406db1546db15575b6db6c402c444457156d01951d50d56d555005511697430d5d145d5d4b57147d5d740151415b5554002cb5b5f052c16c76e6c76e1b6db12cb5b6db0db6db0c6db6db16cb2db5b6db6c2c2cb05db5e30b1702d7111717176c6d700005500559e7000000000042001c0032700000f665485a4454fa0e5755964f4524b5d555656479d54f4f6aa5a58a9b85a8745679d3cf6aaa83a99955a692929997406955955570c357557d145d5d4f575d559a5551d54f4f47076c71c712a1c751df1e1c796875951c71c7471c71d1c71c31c71c3871c71e57575547071d071d78d1e1d875d1c7471d75740455d76a755767557557d5c4d2d1575755550d0c355554d4d534d1b6c40c34cb5871e9c39e70d434d670e79c3555d5d555d5d132d175d0d7435c6b43d061d57434452b0f5d176c55551c769504d74d3c06b0421c030005c202b0f5c0055001c728004d74c3c04f01c8700eb007000ac1c70000071ca0072c700c71c3070c33d3d1c71e1e871c00c0eb17171cac1c71e871c76e871c7076c1cb1c031c70df1d5c454761d43ad51d4456b471d2c76c751c755551c769550c71c3470000042c00200882a80000c02c72c7aa0000000000000175c21c1e1e071c1c71c7871e00171722071c1c7a87471c72c7401c31c71c71c31d71e878b9a91b5caa002a8aa9baa83076c6c75c7aa0a0a082222226ca00001e1e001c71c7871e0000000000402c01c0300700155155d15aa55946651c755543575aa55555454555655d5 23 8388607 9 511
def hc_28_2 : Nat → Nat := unpackHintV5 0x80dd167f60be7dbcd27c08da79c12477f4e675555073311271150e6f50e26d7cea6b98f26a54a267fd2c6495b46285086085005efcc45cf90259a5aa585ca456092a53dd165254c450a0da4d9d824bd0e649fcea4880be45ed4a44a8a24245323fe1323d35563af5203928e63754ea34c14a332cca3109122eed0e2d38da2af1242924e627a0c225015023bca22218d220d4a21f10e21cbd2a1a9116190cc216b52c134db41025940e15080c15000a98be08c4ea06e0f20558c40355020001aa 0x3d3d1e1e47871d1b6c51c33cb5a1c31c7a9c79e71d473d6871e95558d5991745d6751d56a95679d56a95755555559575515d515515591955d50d5050054b0002cb155591d42cb154b550d2d5b4db4c0044141444440009c000002ac00071c71c701c00eb001c71c71c71c700000000001c76c71c71c2cb0001e1c21c71c71c70c71c31db1c71c71c71c71c71c1c1c002c070707070b2c0aba82a829ea1e09a8b9001db0f1cb1ea9baa0e6e800888828288878071c072c7471c742cb0001c701c71c71c71c31c71e071c1c71c71c71c71c701c701d7000b01c1c1c1c71cb4b41cb01c1d4b1cf10b1c71c7878b1eb1c71c71c7acb1cb1c71c70c70d5d2c071c72d2d1c71e1e1cb2c7ac2c2cb6c0b0b52db1071cb2cb1eb2c72e79c39c3574b2c0000172cb5c0170cb0db0db0c00000001700000002c0401c0805c00c04d32db56cb6db6cb2cb036c6db6db6e31c72cb2d32d3adb6c0db0d6d8c155b5156d152db6cb58d5564752d36cb558d4436359d39d355555454555554c2d2d00bad31302c3db3c6c1c0130ac0db00000071db1e031c36c1c78db6c72c76c76c71c71c76c71c71c71db1db1c71eb031c31c77db6c071c7070c76c7236db1c71d1cb1d1c76c71c71c71c71c71c71c71c71c1e1c71c31c71c71c71c71c77db6c7075c7071df8df1c71c71c71c71c71cf6cf1dba6c76c76db1db1c71c1c70db6db0b2db6db6db1db1eb6db036c39b80f3cf3eaa6ea3eaa2a9ba789a8b9a9b1db1cf1cf1eaa7a20e9eaaaaaaaa2a2aa871b00b2cb2c2cb02cb078781eb071c0700070ac0c7000000071cb6cb071c1c7871e1c71c71c71c0070c7031c71c71c71c71b0002c070707071e1c31c71db9c71c71db6db6c71c71c71e1c76e1c71c71c71c31c71c39c76c71c71c71c71c71c71c71c76db6db7e37c71c71c71c71c70b2cb2c787801db1c1c072c2c6c007000db0000071cb4b473c756c73c75076c8c71c71e1e3c71cb1eb1c71c72c72c71c7ac71c70c70d5d5c071c78cb3d2d4787a1c71cb2c7adb56db51b6db071cb2cb2cb1cb1eb9e70db9c357578c06cac6c7c0acb2cb2c0001b6db6c01b000b2cb2c000000000030d76d76db6c00c0eb1b5d76c6db6df7db6c0036c2cb1c706c36db175c1b6c5d75d7036c5c35c39c39c305c6c175c5d71f5c5d7035c7c300c35db05d5cb5cb5d5e5c75c75e005df0c35d75d1ad545351559d2db6cb55551d2d36cb52d50eb556d36d3555555555550006b00006702c000081c12cb4013000c4c12cb534d34c0000000000001554d54b6db2d55591d4b4db2d554b6d36d355554545555554b14b2d4b52d531d3931d38b6db2d2cb534d30cb2cb0b4d34d32d2cb534d34d134d135d6d2d5554d4c0000100154081c00154279d39d300000000000002c72cb1c751cb4d0b2c070751d34c41c72c7ac71c71c71c787871c70c70c71eb2c72c757472c1b3c6db071cb1eb1cb1c71e1e1c74f4b2cf4d4f4fa4cf4d92cb2c7acb1cb2cf6cf0db0cf0574f1cf2c751c71d6db1d34c751c71c751b6c1c71c71c72c71c71e1e1c70c71c34c71c71eb2c72c71c747578c0b2c2cb071c72cb1c71c787871d2d2cb2d352d2c132d340f2cb1eb2c72cb2c39c32c15d2d5555b55559d1c71c756ad55471c71c751d50eb551c71c7555555555553d3daa5aba962a6e169ea1e55531d31d1cf6a93aa0e4e999659992929987076c71c70f4f479471d471c71d551c751c71c71c71c31c71e471d1c71c71c7541c741d7554747474755554c34c3554c34c3555555554d54535455455475644b54354f3eb3db3cf3db3db1e1e0f6c4b2d474ba2c71d93cf6cf6c36c33d3acf3cf6e9b170f3db3cfacf3cf6cf6c73e871e0f6c4b2d070fa1c720f3e70e70cf4eb3cf3e73e85c3cf3cf3e2aea8aa87aaa2aa9e6c76c73c73c7a6ea0ebaaaaaaaaaaaaa871c71cf6cf6c71c71ca1e21e1e1c70c71c31c71c71c71c71c71c71e1e1e6e6e3eaa87870000042c00ab0000a701c07878007000c1c071c71e1c78000000000000f3cf3eaaaaa1e9a8b9a9b1db1cf1cf1eaa9baaaaaa8a8aaaa872c7471c74f6cf6c72871e87a1e8787871c70c71c7071c71c71c71c71e1c7a071e075e6e6e3eaa8787000008aa00402c08002c72c7aa09c00000000000155153d151e1e595564751c71c7551d543475871e55554545555555aa559455b45599c79c755aa59d5555555151554f5cf5eaaa870c70c70c70eaaaaaaaaa87aa21ea261ea6aa2a21ea0ea6cfacf6cf3e36c6db6db0b4b2d474b2cb1c75b5b6c787934db6db0db0cf3cf4cf4eba6c5c5cf6db3eb3cf6db1b6c12e32cb507071c1b6c7871e4d39e70c79c33cf3d33d3ae3a17170000042c0000071c71c70001c71c71c71c71c000000000001b1c71c71c76c78c71db1c71c71c71cf3db1db20c70c79b6c71c71c71c71eb831c36df1c7a6db6db6db1c76c71db1e31c71c76d6cb6cb6d6c1c31c76e6db1db6c76c76c71c71c76e1c6db1c36db6db6df8df7c71db1b5db1b5c76db1c71db1c72e31d1c71c75b6db6c71c71c71c71c71c71c71c71c71c71c71c71c71c71c7c71c7071d76db6db7e37c71c71c71c71c1c6c71c71cb1c76c71c71c71c73cf1db6e6db0c71c7871c71c71c71eb831c307280b000007072c72c0100b02001c9c00270b1cb1c71c71c00c9c0000000000000155156d151c71c75551c71c71d55471c71c75555454555558c71d1d3c71c71c71c71db6c71c73cb831e1c71c71c71c7ae0c70e347698d5473c73d5475156d15654759c79c7558d1c71c754363555555554545551b1c1cb1cf1eac787878787878f8f87aaaa1eab831e22aaaa3db3db1c6c76c1cf1c71c73e3e6db6c76c76c73c7aa1c36e0e6e6e3e87aaa6e1c71db1c71c76db6db1c1c31c71c79c7071c71c1c71c71c71c70c71c70e71c71c71c71c71c71c71c71c71db6db6df8df1c71c71c71c7 24 16777215 9 511
def hc_28_3 : Nat → Nat := unpackHintV5 0xcf30419e301b3a80f671020caf1998ab59b00ca55e74d2ba6941707232d4e6059a47cae627558921a9fc8b527cbea181bd382572622714ae4b092b9891e23aa2da75435d2c8341bd0142a1eccae3bd4e2738a10dfb3b1b405b34f4c666d18cbfe6e1710762b71585391a8a073593386b256c824799a08a8259082671f64d03c712c73e280d489a18fcca2ec998574328982b311c89e1e6a94364348618580ac4b613591820b3003784f05f87c070a7409327008650000086 0xd1d1b8712b2d4b0dac0c875e2d2daa2e5a58a8b85a87454b2cb2d2cb6aaa0ea6655664a4a662d2d1c1cb1c71c41e1c751c72c71c751c755471c71d1c71c7471c70c71c70c71c71d2d2d55071d075d1d1d1d1cb4b4b0b2cb2cb10b0cb2d4b2cb2d2cb4b1cb8b1cb8b2cb2cb2d4b2d556d36d34b4b5542cb42d755b530500b2c550b2c552d6db02c4145111104b5055005475654b543541ac0ac47c015400015401b1b6db6c0000000000006b040500f0001543c70270f3d33c0000004b02816942a1c16a1d402712cb6aaa83a80061820828288806b0055043c814003c04d30700000004b007871c147871d4071c1471d40071c471d1c71c31c71c31c71c71c7001101c701d701c07070701ac015411b4c0cf3c014004c09c0000005b2db0130db6c14b0cb2d46db12cb47878136c14b2d409d39e74c0063105c17009c1300005500559e700000105c005c0000001010070201700300140152c000b1c551d56475072c552d5434b51c71c7001450505111101c31db00b2c1c71d1cb1d076c71c1c71e1c71e1c71c701c700071c71c71c71c71c00075c071c2c0707070700001e1e005c72c7871e000001701c005c0000000b01007020170030002eb02c0acf08703d2cb43c1b01db0f6cf4db3c0000002cb02cb087008787888b8b801c701c721c7a1c780000000002b2b2b2b0001c1b2e2e2b2b2b2b006c2c72c7876e2b2b2b2b00000000071c87aaeaeaeae1eaa001c7071c71eaeaeaeaea8780088aeacaeac888aa1cb1d1c71d0b2c002821e1e1c71c31c71c3071c71c1c71c7871c71e01c701d7000b0881c1d54f5153d152e3e595564742db6cb553d5434f58f3e555554545555500000aa80100b02000b1cb1ea800c00000000000003db3db1c7871e1e1e6c6db1c71c6d3cb3cb6d81c31c7a6c76db6c76c73c7a1c7aaa6e6e3eaa86d786d79b87173c28aa1b6c5cf3d7aa05c8289728a25ca087a098ba9aa00a97a83a873cb1d471c76db1cb2c9b071c71c71cb1c71c87871c71c71c71c71c71c71d1d8c155b5156d151cf1cb551d464752c76c751d55435471c71d5555515155554f0b4b402db3c3c0b003c021c6d36d31b076c6db000000072b071f0071c71c000071c71c0070007071c71c000000000071c71e1eaeaa1e7eaaa1c71c71c71c7aa1eaa1eaaaaaaaaaa1e1c1c71c1cb1d1c71d6db6db1c1e1c71e1c71c71c71c71c71c71c71db1c71c71c71c71c71c71c1c71c1d76db6db7e37c71c71c71c71c7a5c71c08871c71c71c71c1c71c7076db7c71c71c026c2cb01e1c71c71c7175c21c1e1e076c5c75c7871e05c6c175c5d721c1e075c1c70a5db05d5cb5cb5d001c7a1c35d75c70c71c782c71cb0b2c000a1e1e1c02c2c81c71c7071c871e071c0000000020b1c72c02c2c06c000071c71c01c6c0b1cb1c01b000000000000071c71c087a87a87a22a1c71c71c71c7a8787a2a1c22220a0a00222c71eb2c2c1c71c71cb1c1c0702c0001c000010b00ab0001c7878007000c1c071c71e1c78000000000000002aa01f0022b001c71c7aa001c0000000000050054b0008b1655591d42cb154b550d2d63cf800104141444442cb02ae82aa1e9a8b9001db0f1cb1ea9baa0e6e8008888282888002aa02b0021f002cb2cbaa006c000000000002002cb2cbaa01cb0b21b1c0c0b2e8001c0000000b2c079b1db1c1e1e01c36db04b2cb2da1c31c7a01db09c72cb2c7a1c7a00002c2205c1709c070000aa005cb2d7aa00002c000205c0000000b010202017003000040010b0001c020704b1d00003011cb471c71c000000000001553d5471c71d55471c71c7551d5434751c71c755554545555554b14b2d4b52d471cf871cb071cf1c72d2c74f6c70cf3c70cb1db1d6c72cf471c71d0f3d0f5d6d2d551d3d6d1c0001001540700550030701c71c70000000000003d3d1c1c71cf1c51c31cb51c71c7471d1c71e1c71e1c71c751c755471c71c71d555073d071d1d1d1d1d54787965471d54f61c795555547555513d51551511d5953d50d5a1d2daac787a87ab22c1e1ea1c71c71c71e871e66a22a2d1d1e1eaa87871e2c9b07a871c71c71e1e1c799aa8895556aa95ab54b10b5b592cb1c76755554440040010b00800207062d00000c04b2da780000000000000156a9556d5592db6cb55aa5435b55555554545555555aaa56acb42d5556471d6d55555554b14b2d4b52d4b29b1e8ba6e98b5b6db0db6db0cb6db6db2d2cb66db91b5d1b5d5b52d55996d6c00015401080055aa000e700000000000007c00156a96ad5557d9ac71c71d56a95475555555555555ab2cb55aa551e47439d69551d5555555 23 8388607 9 511
def hc_28_4 : Nat → Nat := unpackHintV5 0xcb846c9424c6e26c5618c3a1cbec4ebd01cbac24b901cb5c34b3a22b0e2caa46a9dec69ba24994269583c918408f2268de148d20c8b022860507fc647946877a1a7522873220702306b25065260602505ba4859e1c5801e55a265421851e244ec324cc204c4084b4104961e4702645c144401c3d868348902de6a2647a20a5a1d6341a234162401461c0ec5a0ce1e0ae200941a07a1a05c1e048140242400024 0x72b077db6c71c71c71ebab9b6cacad76db1e0c03ac701eb6c3030b4b47070881c1dfac0cb0cae4e2db4badb0c0c080454003c0f50ac700b1cf6ad1e2cb1c253c5474752cb54f4d4f9d51c73d3d1c71c7687471c71c7471c71d1c71c73e3e63d547871c7aad7ae9b9c781eb9ba70b2e81c00c2b00b002d2d1e1e00000b00c72b87aeb226eb22ab5eba1b0000550055aa00000000004b2daa002cb2cbaa00b00000000aa002cb2cbaa00000b00004f13cad3cf4f6ad5eb1b16c0cf6ad5d6d1b0c0001540156a80000000156a955b6db6d56a9555555546db156aa79d56a94455556a95556a955555556b6c3030f4701eb8ad7ae831c036c0c0db1b03aeb6c4b4b2d3c3adb0b4031b6c833c786e1c3e0db0e5e3d2cf4f3cb0e0c33cfa871c880adf5d7adf1c73e80b2cf2c679cf3cf3eaa8f1c75c74d35d7071cadb6df1c7071c1b6c71c71c72b1c7071c002b071c71c72cb00007082700030cf3c005b010d554eb5c32db6b1eb532d70c76b1d3430d72d1db1eb1c0b06b1c259cb2e950c35591c543552d3d0daeb4346d70572b5dad9757535747435345c53ad746c4ad4d761e5 20 1048575 8 255
def hc_28_5 : Nat → Nat := unpackHintV5 0x942508fa488e4168c2228a220880228760a850268361a81a1c7f02a7c82878e3a76e207521c7421072a1870a206fa106d8226b22667042620505869a55a2c542185162c4fe184de204be204a6184624444a18406443d6303a6303842236a1a362083521033a1831a2031208302102ea182ca20286442424422c161fe2e1ea141de0c1c01e18838176121502613e1211e200fa240da200865402e580260800026 0x1561c78015679c00000000154015400000001179472c0b81c6dae5d479cb6134767821621c1b3d7a5888aa1b26cacf69b86eb5759baa0eaba1b6c471da66a8889f2c6e20b030b7d979505df5a5f13991d8f956b7d75870870874b5d4871b01e4f5df2d70a1e51e1c71c78787a1e1c71c75547471c71c71c71d547555551d5547540df2c6c3030b20b7d0df3c1c34342c7c2d2b5df50d6b7d750c036c0d40db1b0b0d4d77c5e831e0d47831e1e437d35d5d4eb1b01e0d76b536c87a0d7471c6e1c36c1e00c6db10d346d4c436c35761c790d361d4e431c357430e354440adf5d75d8d430e65aadf5d75eb87871e5cac87874c7ac787ac5eb8787002d2daa20000015cacf575747abad1e6b0780d7ab4b6e2e4c785eba4c06b0055000c304000f0ac00b4b60001c70c70c003e2b2adfadb6db 20 1048575 8 255
def hc_28_6 : Nat → Nat := unpackHintV5 0xba624b8e18b206ead44cabc18a922aa741ea6410a4420a1232a02109da289ba2098e2c9761895a1c8ee6c8d21c8aa288822884e34836188181e800187d62a7c6107a620774327423272220712106ea286be2c6a61868a1c61e6c6021c5ce345646a542225162c486904701644e2242e2040c223f21a3ca283903a3741c34a2a32a2031a10302182e2202d2102b0222169a1c650100c60e0200b0300605000060 0xb4b05c51c00b02c00a800000962c30c02c02002c2c0a9e95610675564755501c6c72d1711d1b1c0ad2c1c00b02eb45b6c4b5c7db1d471c6c1e837c76c71e4ad5c4717ac2d76db2d0c03acb02df6c3030b0b0787a3119e30b0b7e77eb031c314eb5d1b4aeb531741dad3435711db07ac04b1ae8ae0f6e21db872d1791d6e1e20b82ae176e52df5c6c76d472d177d1d6c71cbad91c7a1e1c037c76c71d7ac71c73c1d0e83acb1f0b1e31b6c071c0d0d9e3997c2c2e77eb6e0c38255a54b2d5414252d552d33cb2e752d6c154b539acfa1b3c2dacf0f6d3c0b02cb2cba09cb2cb2e702cb2d76c134d75d1715b2d0f11d1dad715b9cb44c5b6714080005070030ac000b4b478780000870872b01c2d87ac5d0f1f111d5c1165df5044df116c2c116b5df51b171b6db6c01b6db6c01b1b6db6c006c00001b01b01286db6c6db2c2c1b002d6db6db6d2cb5b6db6d6cb2cb5b6db6d542c2c2c2c2cb6cae1e07030b6b170721c30000550055aa0000000000005500551c71c700000000 20 1048575 8 255
def hc_28_7 : Nat → Nat := unpackHintV5 0x98e5d2e07a570a4a80c93e252309a381c467128ae410ad620c92409207bea8f4471df923bb087504ce1519b992360266a830d18718fa73111c60834bc0a16f122cb265704ca68f13d20270144d41896489258e23c1e4524c8746105921f2323c44076050e50e1c60837c206bc78ce1316868284984b4a892881004a1d25c350a866080a74a12e401f8c834160630a0aa380dcf0180700060 0x6cad7117171eb1707176eb1c5eb21cadb0b45c72b004b2d0aa0a000ac3c6b1b10d700012cb4026db0db0c02c02b4f1c3c1db2b1701d5ab1441820c34b5ad5446b0c0c1eb0713cf1eb8adfac71c77db2b1b1c76db6db6dbacac1c7ab1c71eb0703a0eb6cac5c7071c4b2d0c0c887c5c5eb3e0c392d876b12d2c76b172bad701e76cac5c1c9eac38781eb02cb87aa0eab8fa071c4b2d88aa8f22ae207ae00aeb5c21eb1c3031b0b6b170aeb5c036e831e0e0c78783aeb4b4f3d1e2c3acb479432d2cb4b2cb0c871e036c2e1c5e032c70c5c00b2db6c30e20aadb6df7d75eb0a009c000270005b5514b5c06c751c0b0000000074740c32c0002d05c4746e1d2e5c876d4728b2aa071c28143e0c3a228b4476c1cb45df475b1c75c2c71db1c7608b02df1e2070704430c2c2ca072cac0b00b0001c700001c70b 19 524287 7 127
def hc_28_8 : Nat → Nat := unpackHintV5 0xb6820b3830b1a1eaf822aa058a7828a5c1ca421aa142ea12029f81a9dc1c95e7e8b4aa89a1a8801a8621e84e1483c128300c8280880e1a7848a77c087562673a1c722186d44e6b61e69620666306481e626225ce585a628580265542c52c284de4e45e8036ef03561832a2c30c1e2f21a2cc262ae1e2802e260202481822e1a1be701b80617e3a0f48a0d81c0b2260981a06a2e04e1c04c020301c0161a00016 0x6ad5bae71681c00c2b005ab16b6dab6b51c31c78d6ba871c71c440ad633dab5d57575c4b0b15c2071db0eb5c870721744b2b88701eb2c71c7adb6cb1c71c76db1c71c71c78c71c71c71c71c72eb2cb2c2c1c71c7acb1cb1c71cb053ac4d2b535360d5d1d4d744d2b476ae0aead701c871c71c1cac0071c71c71c71c07000000006b6cac5d1d2eb6c2d1c0eae0c1c711c740c322231717adb0b45eb101e7ac161ea83aae82b840ac7adb0c40adb6c0636b221b6eab4d38c02dad701c5e31c71eb2b8d4721c33ebadf5e0830e6db1c72dbacb6db6db8d5471c71d5471c71d5471c71d5555555575d75c71c71c71c71c71c71c71c71c71c71d75d75d75d75c71c71c71c71c71dbacb071eb1dbacb52c76bac5c85d1c7ac72eb4f6cb0f474f1c6c4f2b03c721eb83ac3aad5d82e87871e030c4b2d2a1caac788a88876c71c30eaab831c71c71c1c001c71c71c71c7001c00000000adb4c4d04c72b87ad79b0971c3ad786c5e1793c2e608721eb5d61caeb0f07 20 1048575 8 255
def hc_28_9 : Nat → Nat := unpackHintV5 0x81d0a3e3ab1d9588deedc6896e31a2a97a130adcf450f5f2691e9229208789c3d8641e7050f00387740c3b2081c6130d90a06a2263331e193860c0c905b2542b128151870a5c305022c27d0413a8409a0344ae2225106124840900244740c23604114868864404181a1f9130f507875058380281b20e0cd8b86303c2fe1a147380950e849c0c1c48a0de040690602fc4c1582609913039138170580a0180420e00d9380303c00018 0x1744706db12cb41c7075d71d76d75c71c707071c71d71c7ae0200b4b42cb000002b2ac8700787870c70c1c721c78000000ac01cacb2cb2cacacacadb1db1cacacacacb1cb1c00acacacac0000b3cb3cac21eaeaeaeaeac71c71c71c71eaeaeaeac8888aeacaeac88b1c71eb1cb1c71cbacb2cb0b071c71c71c71c71cb02c71cb2cb2cb2c2c1c71c71c71c7071c000000007ac7ac7ac7acb2c7ac7ac7ac7ac71c71c71c71c71cac7acac7ac02c07072cb2cb070acacacac71cb1cb1cacacacac0000acacacac0072b1c707070ac00702cb001c71c7071c71c7072b001c71c71c71c7001c000000001c71c72cb2cb1cacb0b07071c72c001c2b000001c71c71c71c71c72cb1c71c71c71c71c72c7001c1c2c001c072d2cb4b2cb1c1705c00002d2d071e1e001cb001411a11a1c71c31c322a2d1ead6d9c00b4b4787800002b12d6c0156a80156a80000000001540156a80000000000001540156a800000002b6c0c74076c1eb036c76cb1c6db11cf4786d11e1db1d55c57516b0f4ac5acad745d22e1e07aeb5740bab4e1e07ad2c74b478d4b44eb0cbadf5c2030cac713076e1d34b61dacf474b6bae5e01cb001c7001c4b2d830e0ac7000001b1c700c30ac0db2c71c71e1eaa1c71c71c71c78a1eaaaaaaaa6b1cf1eb1ead5d3d3cbad6db1eba3adb6dbac71eb2c76db1c71c71e33c7ae6db2eb432b032d1eadb030c2d2d1e1e1117178cb47ab5703ac30 21 2097151 8 255
def hc_28_10 : Nat → Nat := unpackHintV5 0x8a40226068842a1d088406a0d0682819fe187bc79ef007bc01e71076471d50875401cf0c71849be106f801bb066dc21b7006dc01b3086bc21ac066a419a30c688099c0c6445991006440188125f06178085e00178005d41975005d4016c125b00168085a0016800509312f26444f105183dc70eb18354b0cd1032420bc1a2ac88a50c274407550131484214039a0001c 0x1b1aeb4f62b57aeb3dab57ad3e9d762baeacaebaeb441e2b2b8aeb6eb2aeaeb0ebac2cfae2b1eb6c7acbac70bac7aebac8b0b2c471d692cbaa22adb0b41c9c1c711c74a2aa88ab81c1eb034c1e4e1e4eb831cf1cf4e1c4e1db0b61c84d2c74c05c17000001a4001b0db0cf6c000087004b2daa01cba00005740b5b1b6c51d551c78791d6b551155c4b0b1 18 262143 7 127
def hc_28_11 : Nat → Nat := unpackHintV5 0xd1019242ece5d80b3214a7290150869d11380a6434a8895011c3a1c743808118ec59b8837006e00d6199c433806700cc097882f005e00b6195c42b805700ac095412a805500aa0148329004f0c9e012852482490092011832300430c7e20fc01f8039185a607500d061a0032083ca0606090c0c180060000 0x12b5dacaeb7d6b5eb5adfac1cac1eb60c4ac7022daeb174ad36eb04ad31eb26b5d576b5eb2baeb6eb1ebaeb2b1eb80055471cbaeb 15 32767 6 63
def hc_28_12 : Nat → Nat := unpackHintV5 0xd103440d00b156c21afc6b83ae00b51ab50aa1aa80a90a986a50a6d4981a546921a4428b320167c21f007631d807509d027401c086f09b826b1998a622155a52193c64360d1e3308cc03300cc02d30a482900a0228009c22608980222070c1b086061800600123019803180c00018000 0xaeb6db1c71f0eba1db2b029541b2db8b2cacadbacaeb85701c2bac0b4ac5ebac2dac5eb274b5c145eb0957aeb1f4176b0adf7df 14 16383 5 31
def hc_28_13 : Nat → Nat := unpackHintV5 0x8f008f008f008c0c86187e207c867c807c80798c7980798075906e9c6c886c80698c6512611061005f865d885d805d805b88598858065686538c5284528052804d164b084b0047103ab2349832882f0e2b102b00280c1daa1d801c841c801c801b061b0019861806178212160e100e000d820c060a860a800a80061202100008 0xaeb1ebac7aebabac7aebac2baeb0aebacac65cae2b0aeb1eb0acaeb0ebac06c1c71cac1caebaeb2baebaeb2c71eb2b072c0700b2c0b02c00b0470c722bac72b0b87aeb6c7ac2b0b 16 65535 6 63
def hc_28_14 : Nat → Nat := unpackHintV5 0x9e089c869c809c809b0690aa8d8c842682087d9271b070066d0c6814660864086400601060005e085c865c805c805c805c805c805698538c4aa44a804906460c42103b1c380c3608330c3186300630003000300030002e862b8c2790209c1f061d861b88188c1880158c128c0c9803a403800380020602000200020002000008 0x2b1ebaeb2ebaebaeb2ebacaebaebac1c7aebaebac71ebaebacb2cb1cac00aeac2b6eb6c7aebaebac72ebaebaebae2b6baebadaebab3ebac7aebacacaebaebac2b4eb2bacbaebac71ebaeb1c7aebaebad 16 65535 6 63
def hc_28_15 : Nat → Nat := unpackHintV5 0xa80a80a80a80a80a80a808527867807427407406866806806426406405c45445405405404864803c63c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03442c42c0206200200200010 0xaebaeb0b08abac20bacac 12 4095 5 31
def nh_28 : Nat → Nat := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (hc_28_15 (Nat.sub p 960)) (hc_28_14 (Nat.sub p 896)) (Nat.blt p 960)) (Bool.rec (hc_28_13 (Nat.sub p 832)) (hc_28_12 (Nat.sub p 768)) (Nat.blt p 832)) (Nat.blt p 896)) (Bool.rec (Bool.rec (hc_28_11 (Nat.sub p 704)) (hc_28_10 (Nat.sub p 640)) (Nat.blt p 704)) (Bool.rec (hc_28_9 (Nat.sub p 576)) (hc_28_8 (Nat.sub p 512)) (Nat.blt p 576)) (Nat.blt p 640)) (Nat.blt p 768)) (Bool.rec (Bool.rec (Bool.rec (hc_28_7 (Nat.sub p 448)) (hc_28_6 (Nat.sub p 384)) (Nat.blt p 448)) (Bool.rec (hc_28_5 (Nat.sub p 320)) (hc_28_4 (Nat.sub p 256)) (Nat.blt p 320)) (Nat.blt p 384)) (Bool.rec (Bool.rec (hc_28_3 (Nat.sub p 192)) (hc_28_2 (Nat.sub p 128)) (Nat.blt p 192)) (Bool.rec (hc_28_1 (Nat.sub p 64)) (hc_28_0 p) (Nat.blt p 64)) (Nat.blt p 128)) (Nat.blt p 256)) (Nat.blt p 512)
def f_28 : Nat → Nat × Nat := unpackForestF 0x7a6903bd479de830ea92e75414369681b493cd6c226b0093566a9aa342d51276a890b54085a9b54d1892680d53352899812dcb11a6584d32a0798f834c65ac5e2942ef6a977354ba1a85d0572e64a970350b809e5bc8d2da2a16c134b5da85a4542d02a967b40b149ed7c112b84b955450aa8ae546912a32895085ca71aa526d528c69944b4ca24925105328808143b44a1c144f40e6784773c2339e01dcf00ce7729f3b9479d8274e4d92718c9384649be324ca9a2632a93136c984b64c2182606c9300289591c4a68e24dad923b6091922c8b182404d9200288fa2f4785723c2a91db528ed2f47694a3b2931d9418e9b646d5b2346d917a6c8ba324428fa1f2710f9348789f43c4ca1c2a90ca4686424c2a552122a908d60842b041eda20e49907028829a140eda203699013687dc9a3e80f1f325af885c7b81abd91a1ec8c0f405c799b43c6db1e247cee04c769243b4511d9268ec14475d1c3ae8d1d7268ea13474da63a5141d2298e8b44744ae3a0d65d06a2e812974090ba00c9cf294e614d72096b8b181c22aae082470229380d79c02a4e005e7002937f191bf078df4646f5aa37a4b5bc274dd86c6e83636c151b50a8da06c6ce36366db1b3468d94606bd26b5e915af462d703c6b42a3580d1ab4d8d54646a81a3501b1a70d8d2c586952a349581a4068d186c6841a3401b19f8a0ce4526712d3389599b0d8cd2356689a32f1a197298cb84c659a0b2c9359626cc8c5e644aeb21179904bac7a45639b231c9918d6c8c6b58635323051a182098bf93e5fc9b2fc4bd7e256bf1275f891af2d91796a8bca645e1b62f0d51774bcbb95d5d9b22ecd51756a8baa6c5d1ad2e8d597447cb9a565c5362e21b16b6d0b5a645a92a2ccdb1660d8b2468590262c29a1612c8b015457d242be5115e268aea585752a2ba5515c470ae2345709a2b69b15b4c0ad4645691c2b48d15a268ac954561b62aedb1576c0ab96c559b22ac53156288aa934551a62a71a1538c0a994c549a22a45b1522c8a8b525452eaa29355148aa8949544a0aa2149506b4a8356541a0aa0969504aca812954090aa00c946288a204c50c9ea7e1153d6d89eb604e4262701b13648a9b0444d1b62685b1340d897c5e4b5b424a9b1236d89186c480af2405591f29e8f94b47ca3a3e50d1d0d88da6846cb2234551192888c24846122230511172a88b36c4563022a5b1146c88a15c4452f2229491129288941444292211491049a881564302a2160d10a4d884c644241a20c9b1032d8813644042a2000d0ff4d87f86c3fa321fc0d0fc6907d9253d8929ea494f429a7924d3c91c9e48d4f147e78a3b3c51b9e28ccf1076788333b1221cc494e307271135376309ba138dc04c6da6c3692e1b2970d86866c24f361271b0934d808669b5434a321a2d50d149e68a43344159a208ccf28a64a5431caa98c514c42da61125308921840a0c06d46026e3013317e97cbf4b65fa572fd2997e0acbf0465c0392dd3296e954b70525aa392d41c9668e4b26c2593492c824962d4cb08c25824e2c01495d1b0ad8bc56b532b120154db8aa4c4550392a631152db8a96d854b622a5371529b4a94d854a652a531152974a94b854a552a493152490a905253c6129db694ed84a76ba5384e29c1f13c5b09d6c84cb5f265ad932d5c996a64c04925da312e9189709248b54235a491a1248c69446349231a4118d188c49446248231231185188c2884604922ab09149788a05244c51221a811014087ad243d6121d2f10e0a484ac44246a212311089b8844c44202920926102d0c8147c402401fa350fc9b87c8d43e4621f2290f8da87c0dc3e05e1e9228f28d47868a3b4611d8270ea4bc7524e3a1251c9a78e4d0c7106837a451b91a8dc0d06d6da363451ac1a8d51a46a8d0354611a8a10d41386a09a3504c1a8210d24bc6924e342451a11a8ce55c6726a33925199268cc8f46646a3234a191a30c89186409c3204618da78c6d0c6349e31a4318d1f8c68ec6346e31a3318c9b0c2914604aa300551802a0bed985f46a2f83517c1a0bd1885e4da2f162178370bc1b45e0d82f062176320ba8d45d06a2e8341711a8b6d945b6aa2db4116c2a8b51885a6da2d35d169aa8b4d045a2c42d06e168368b41b05a0c42cb5f165ad8b2d5c596a62c562162330b0d985806a2bd6215e350af198578a22bb6a15db30ae5085709c2b84d15c260ae108566822b24d1591f8ac8dc5624c2ab65155aa8aa994554aa2a255150aa8a85145425e2a127149b68a4d74526aa2926d1492e8a49545168028a4d144200a08fc5046e2803c1401a0a00985004827c6613db309e9144f46a2786e13c3309cd584e2be271571389a89c4944d8d426c66135b509ad984d49a26a3d1351a89a1b84d0cc2625a13120096da84b6cc25b4a12da30969984b48c2586e12c330961384b08c2535f129ad894d5c4a6a62525f1292d89495c4a4a62523f1291d8948dc4a466251561289b0929144848a233621183708b1984428a2015f100ab87d16c3e8a61ea450f1228781103b0a81c8550e1b7070db0386c41c1620e0370701b4380d81c0620de3306d1a8358a41aa5f0d52b86a934352681a2650d12a8665543328a199270c536862974314aa1784c0bc1305e0902e2be171570b52f85a95c2d0b8168540b41305a0902c6d4163660b1330581b82c0cc15c5b0ae2985697c2b4b615a570ad2985693c2b486159560ac2104a9b0248c810452081af840d6c206ae10353081a08388fc1c4660d25f0692d83495c1a4a60cb5f065ad832d5c196a60b45b05a298288e41446a0a1350501c826d341347609a3904d1b8268d41326e0993504c1c824d241228a0904904629822d7c116bc08b5d0452b0229381147c0892504414820d4c106a20834304127020924102ba080530402881ed5c0f6ac07b5503daa01e9780f4ba07a4e03d1f01e8f40f24e0792503c1481cd780e6b407356039a901c4d40e07206b5f035ab81a97c0d4bc06a5a0352b81a9580d4a406a4d0349381a4940d052063490312e8189540c492062450311f8188cc0c09205b5302da8816d0c0b4be05a5d02d298169440b49e05a4d02d2281690c0b47e05a3302ca701614c0b0a20545a029af014d680a6ac053520292f81496c0a4ae05253029268148e40a46a050390262d81314c096b404b560252f012968094ac04a5202527012908090520445b02229810d78086b60435a021ab010d4c086a40434e021a1810d08084b60425a0212b01094c084860412e020198100c40769e03b4301d2780e8fc0746e0384e01c1f00e0d80704c0335b019ab80cd3c06686032570192780c8fc0646e0304e0181f80c0f80606e030360181380c0980603a02c52015af80ad6c056ae02b53015a080a97c054ae02a4d0151f80a8dc052a40285f0142f00a168050ae028560142900a0fc0507c028370141b00a09c0504c0245b0122980897c044ae0224f0102f008168040ac02052010270081080404c01c5b00e29806d7c036ae01a5f00d2b80693c0346e0194200c2f806178030b40185700c2b0061480309c0184200c138060980303a0145b00a29804d7c026b601357009a9804d3c026860115a008a10044e8020bc0105a0082b0041480209c010420081f0040e80206c01032005a5802d0c0149e00a4b0052380290c0147e00a33004a780251c0127e0092f0049380212c01086008330041580208c010360001f 10 11
def ch_28 : Nat → Bool := dagCheckNodeV5 m_28 g_28 ep_28 4 15 bds_28 1011 (dagTraceF m_28 s_28 9 f_28) cur_28 nh_28
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV5 m_28 g_28 ep_28 4 15 1011 bds_28 (dagTraceF m_28 s_28 9 f_28) (cur_28 0) (nh_28 0) s_28 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 64 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 64 128 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 128 192 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 192 256 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 256 320 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 320 384 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 384 448 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 448 512 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 512 576 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 576 640 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 640 704 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 704 768 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 768 832 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 832 896 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 896 960 ch_28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 960 1011 ch_28 = true := by decide +kernel
theorem nj_28_0 : ∀ i, 0 ≤ i → i < 64 → ch_28 i = true := fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 128 → ch_28 i = true := block_join nj_28_0 (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 192 → ch_28 i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 256 → ch_28 i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 320 → ch_28 i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 384 → ch_28 i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 448 → ch_28 i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 512 → ch_28 i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 576 → ch_28 i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 640 → ch_28 i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 704 → ch_28 i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 768 → ch_28 i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 832 → ch_28 i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 896 → ch_28 i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 960 → ch_28 i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 1011 → ch_28 i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 1011 → ch_28 i = true := nj_28_15
theorem lb_28 : LowerBin m_28 s_28 g_28 10 :=
  lowerDagV5 (kn_cons lb_0 (kn_cons lb_1 (kn_cons lb_2 (kn_cons lb_3 (kn_cons lb_4 (kn_cons lb_5 (kn_cons lb_6 (kn_cons lb_7 (kn_cons lb_8 (kn_cons lb_9 (kn_cons lb_17 (kn_cons lb_18 (kn_cons lb_19 (kn_nil)))))))))))))) rc_28 nc_28 (by decide +kernel)

def m_29 : Nat := 0xffff0000ffff
def s_29 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_29 : Nat := 0x15370000177f
def ep_29 : Nat := 0x24800000000000000000000002200000068000004040000060800001032000012200000150400001440
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_10, s_10, 4, g_10), (m_11, s_11, 4, g_11), (m_17, s_17, 7, g_17), (m_20, s_20, 4, g_20)]
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV5 0xb705b82d836a1b40da02d01661b30588ab875c0ae0560aa85502a61520a8473859b0c9263c71a2882c1960c0fe47b23d81ec0ee47703b81dc0e64701b68db02d61643af9568aac44f3a2a91028044001f84f827443a01c84d0a6042938fa87823a11c08c8c070001 0x1145122c9a45356896a910db21c304325485489080a20e3641060816a9000e1f92cbda517f8b0ee101fab43b0507d8c0f8181d4203dd687a4b8f2911d0283c02873080ee93dd925baa4774486e6529c827b88477005ede09d9cb2371545f030cc591780c36c6c6c2d8ca551ac302e8186a6a8c8591a49a340385c030ce9359924b2a4564482c693d8925b0a4760486be93d7925aea475c486b65b15cb22c95456288b4d755daaacb45588b4af15959ab2ab45556aca896d4d29a0a3b522b6a254cf0a58d923504709e8d1389c269344c07096d14dc9f9993b2e26e504ccd8a79914b2d28e4e50d29aea023a3527e624ecb09b93133490a0909311d23232443429e6052caca39294345250884910c1421038418ae80d58fd2b1d95b3e4ac7a120f22b9db4b2a48c74518e4a31c356374be6c96cd52b9a253336be64d6cc5ab983532f8b45c97cb52d962572b4a654568a4201435f276b64cd5c95a99215c232ac44550849e101341f0303c95874a30e0301b8ae3455864a30c34f176962cd1c55a18a24f134962491c45218823f0f4761c8dc35198614f0b2961451c24a18413f072760c4dc14998212f032560449c04918001f 13 8191 5 31 11 2047 19 524287
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV5 0xd0340cc721c8302c0300c02f1b4ad0b42b2ac2b0ac2a1a828298a60946509423284a10841f2749d0741d0705c0701c0701c0701c06c5b0685a0681a0681a0681a0608f93c0b41d0701c0340c02104401 0xa41328e54a3d628430a21728644a00927e5c9e94269549c55274149855258189b5526b5c9c14262449b0a26b5c991426244970a25a448c9522944834e5b5318d8ea1d3f824edf1376b4ce543f940de4c1f9205e193d814e5e5356a4c6453f904ee3d378e4ce113f804ede137684ce32548d1423345 10 1023 4 15 10 1023 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV5 0x318c6318c6318c6318c6318c62508420a10000000000000000000 0x2a0a653940a38b14c10260aa52818 5 31 2 3 11 2047 19 524287
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_29_2 (Nat.sub p 128)) (cc_29_1 (Nat.sub p 64)) (Nat.blt p 128)) (cc_29_0 p) (Nat.blt p 64)
def hc_29_0 : Nat → Nat := unpackHintV5 0xf4294fc1a78ef20a7b7629eb3157a145ce6211b96810e4c0738e426e2a07b86422e0d0637f022de909b70450dae09b6801cd918775ee2cd599134508bd0686f3da20ce08b333029c9e1731c05cc3c1a30385cbd41d2e9060b7f926d3664aeeafab7423abc906a6a44a3c2f6776bd966bba420bd8b529a178ae7e23e1e38a8728b2db30b9639c95798a757ab5d3a125446d0cf96c238cac8c111127945885ec31b332448d200844f80a0b800014000000 0x511522a56b9c6719ce22a0000739ce000719c6719c600000001738ee8ce9dbdce33cb870738718d72e18d1063060c000172e3ac01dd1a318c001445572e3870e7511512f7bcb65b756de59c776ea1719db8cf70672f78679bdce338dbb719c19c4e739c18c5cb8e7441e3c3975c33dc2eb8f5c3acf7ba175c1c6e33880c6b39c671a8c6719d3a9ce9c6738d467538ce39cd19d9cd4e3bdc12597b92e568dce3bab496976e3392c44000055005518c6300000000511555cb818318c63511555555518c6355518c6355555555555aa5518c6355aa55555555555ad6b5518c635518c6355555555555518c635518c6355555555a3a748aa39c3873d110b58319d3a758cecc318c60c19ce73ae5c78e73c71ace719c671c33cb5ad6739cf0d751c775c71de869564540c18c7445407a66a468c638645400370000002160ad6801c0061c139d3aceb00000000000006ea0a00b58aab5595a8738aaa8d3a9ce73800882828888aa0028375ae5ae16b15ad69ce339c61ce7139d3ace0f783de00222c7871e000dc010015402058002a800c0e0739ce00000000f0000000000400ae000b5cb8000187096b800000000000005ac0af4154ba5d352e4016b2aaa1c7a0022220a0a22a96b56b5a2d6001415d72d72ceb1aceb18b592d70b1eb582d6f001e3c8878f00000af5400800040055000c0e000000000000f000555a8aad155cb96baaaace739d5551a758e7955551551eaaaaab5aa96bd2c5512e54e75a73b547aa1c7a665569a4a4a6658b5ad6b16ad6b6a5cb5ae55696b9d6759ceb19ceb1a73b1d673cad5a2d68b7aab2d9e9d7aad52aad74551564e739d56a951a755555554545550000e008700002160739ce03b8001ce338ce338c000001e00000001c16b0eb380ee3180c6318c6318d6319c6346318d1c318d638000060c183063063018c06318c6739d39ce8739ce1d678e73c2d61ce738003180ee719ce719c6b39c607381de001c38b1e0ce0de000075ace0003b8c6318c63180200100b0060000000000002aa2a8aaaab2b538ce351dd554e719c6aaaa8a8aaaaaa74ea73a318c671a8ee31a8c6318c18c6718338c70c6338e551a355468d1a3418d06338739ce1d3a318ceb3c739e4e74e339c6aa8c6a3b9c671af5e9c79ce873bd557af468d55546318d5547718c634555156555aa8d55555555545547a9ce73d5551e8aa26a3cd4719c6719c743bd551eaaaaaa2a2aa96759d72e3cb86318d6318c63a1dc63a18318d63068c631a338ea870e1c3aa870e063818ce739ce1d6739c3a739ce7572e3c739e18c671ace719c671d5431d0ef2e5c78f1c79cf073beaa1c359cf5554318c6318c75543bc551354d50eaaaaaaaa8a8a7bdef7bdef7bdef7bdef 22 4194303 9 511
def hc_29_1 : Nat → Nat := unpackHintV5 0x867150ac4613054210a8322103a5604464010f7fd0afe629f74b3e78e7c318f7c15ee42bda057ab12f4229e4483bf1376e20eaa65d00ab9d857340ee3861c249b82056ff0add84db649b6a056cf0ad8631aacc355806ab00d3a39a7403478e67e22c633586cb3009a5e832b96755ee828de04bfb88bf8100ee1dbcc367a05e3d8a868128d0201a034b70526e080c8095d80e48c10d780043 0x173dee4ef3b9cb84ee2eb9727719ef79dd19e671aa7bdef36edd63727725cee4b2e8dc99725ccbdd6f738dba33b7bb738dba33b7bdd9dd19e6b7af0c997b8d0042eb972b38ce30e0175cb5de5ad69738ce7b8ce73880002a802ad500000000000002a802a9ce738000000000002a802a8c63180000000002002a802a9ce738000000000002a802a9ce738000000000002d5a0b59c671800142d6b588ad6719c63c78b5812c172d70b592d712c9cc174e60000aa00ab5400000000000000cd54719c6000000000154015400000000000015400318c7540000000000015400739cf5400000000000154015400000000aab972aa9ce73aac73caaaaaaab75d72582e95702e39e9752c58b11aa38ce322 19 524287 7 127
def hc_29_2 : Nat → Nat := unpackHintV5 0x2a41520a905482a41520a90548290b480a404f967c13e09f04f827c13e09f049b238b125842bf95e8ad505a827ad1928c03a61d00e805cc29290246ca22a0c2829c00a000 0x17b8bbdef3bdc5d72e4b017178b8e5dee17bdcf7b97 13 8191 5 31
def nh_29 : Nat → Nat := fun p => Bool.rec (Bool.rec (hc_29_2 (Nat.sub p 128)) (hc_29_1 (Nat.sub p 64)) (Nat.blt p 128)) (hc_29_0 p) (Nat.blt p 64)
def f_29 : Nat → Nat × Nat := unpackForestF 0x4a94c95281201023c0c3e84c7a6b0ec171d5223a824724b8e4941b00a3305065050c4d71882830a4461050ba911281fa50374a03e9405d1c9fa393b4726e8e4cd0428203453c26876d58e1aa1b36c360c06a950d5221a828328d864180c5aa188382f8b05d5a0b630168602cad058970b122160282a49e5492ca923952432a2945413ca8239502f2a04e525509e361396c270c04cd50989a130382449a489249122922412349e4692c8d2391a432049e4092c8123902431c2d836d746da28d45a1a8ac34d5861ab0ba5b174a62e56c5ca98b238164682c4e0589a0b0381568a26d744c280924c1248c2491048940912412050220e0422b88356104ac1c9583424064570c6961851828a304b56094be1296c252b84a53086be10d6c21ab84353078b40e97c1d2d83a57074a60e5681c200335f066b60cd5c19a98315c062ac0c550189e03134060300a95810a301830028ae0455808a300b4f0169602d1c05a180a4f014960291c052180a3f01476028dc05198094f012960251c04a18093f01276024dc04998092f012560249c04918001f 8 11
def ch_29 : Nat → Bool := dagCheckNodeV5 m_29 g_29 ep_29 3 7 bds_29 169 (dagTraceF m_29 s_29 8 f_29) cur_29 nh_29
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV5 m_29 g_29 ep_29 3 7 169 bds_29 (dagTraceF m_29 s_29 8 f_29) (cur_29 0) (nh_29 0) s_29 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 64 ch_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 64 128 ch_29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 128 169 ch_29 = true := by decide +kernel
theorem nj_29_0 : ∀ i, 0 ≤ i → i < 64 → ch_29 i = true := fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 128 → ch_29 i = true := block_join nj_29_0 (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 169 → ch_29 i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 169 → ch_29 i = true := nj_29_2
theorem lb_29 : LowerBin m_29 s_29 g_29 9 :=
  lowerDagV5 (kn_cons lb_0 (kn_cons lb_1 (kn_cons lb_2 (kn_cons lb_3 (kn_cons lb_10 (kn_cons lb_11 (kn_cons lb_17 (kn_cons lb_20 (kn_nil))))))))) rc_29 nc_29 (by decide +kernel)

def m_30 : Nat := 0xff00ff00ff00ff
def s_30 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_30 : Nat := 0x150037005f007f
def ep_30 : Nat := 0x4a00480000002200000020000000000000000000040004000a000800100032000000200015000400500040
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_21, s_21, 4, g_21), (m_22, s_22, 4, g_22)]
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV5 0x408101cb862c0681 0x7171a5c593d247313c847109c01f 7 127 3 7 10 1023 14 16383
def nh_30 : Nat → Nat := unpackHintV5 0x3600d803287be1ac07a6168820144000 0xe9da7bc0140008000000d804e00 14 16383 7 127
def f_30 : Nat → Nat × Nat := unpackForestF 0x5170e5c193c647113c447109c01f 4 10
def ch_30 : Nat → Bool := dagCheckNodeV5 m_30 g_30 ep_30 1 1 bds_30 8 (dagTraceF m_30 s_30 6 f_30) cur_30 nh_30
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV5 m_30 g_30 ep_30 1 1 8 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) (nh_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 8 ch_30 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 8 → ch_30 i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV5 (kn_cons lb_10 (kn_cons lb_12 (kn_cons lb_21 (kn_cons lb_22 (kn_nil))))) rc_30 nc_30 (by decide +kernel)

def m_31 : Nat := 0xf0f0f0f0f0f0f0f
def s_31 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_31 : Nat := 0x1050507010f070f
def ep_31 : Nat := 0xa0208000004020000060000040002000e0008000000000000000001000002010002000105050401000400
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13), (m_23, s_23, 4, g_23), (m_24, s_24, 4, g_24), (m_25, s_25, 6, g_25)]
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV5 0xa9814f129625242a385450a841cfc39e853d02741cd849b01330e6214c4097072a12520ca019209210e3c1c7808e051c0234146808b090e220853f087c86f415cc7384567a4cc0d8c330065e08b42154528884e8a981528220143e866b48ca317c62f025620a6192c8238846046e78a0f120823040310001 0x7bc6c7b4607aa6c749287a15c799547914478934782447412877b5c7713476a5c7614076254759447513474a567424e73956733586f34072b607216c719607134870a44701486f9446f45e6ea56689456e358669306dc6c6d4606cb606c15c6b9546b14c6a9346a3486994c6935068b406814066130682546794c6713466a5e66246659566516c6494c64c566435663a45630442282f1b0275624d5523d409313b92b311232202f1a8271381f62a5d55a3d6215c61951611503b12b309232182f1a0271301f60a38602355fa345f1385e9345e0342102f198275d245288545d8445d2565ca4e431435c1292e85a5bb5b553595b3535ab5153a3f5a15b371595995359151429333a92b2e04a280462784458a4c582445792857124568245645a55c565535a54b575435653a574c95b4995745149421415313b5293952137341313a12b331272d85a270565192951128509244ea4d50141419313992b329274f84c4f2564ea4e4c15b491574e1292d05a4da454d0441f82f180274cb4f4c3433923a409423713a2484f1f03f178374bb5c4b3514ab504a25d49a3f492333892a2403f1e82f170274894c481444793c47136469341e03f16837460144434e45a353812a1d82f160274534d449364412e1d03f1583743a4d411301c82f150274335b42b574234d41b454124437a3a322364095a401573f9563f13f3413a3e9373e1362c85a29857260561c03f148373d8173d24e3ca4c3c2443bc5b3b4573ab573a34f39b473925a38a563824e37a423715a36957361563594f3514e34947341422c05a2585633b423324f32a472f23d321423183c3145b30c57301562f94e2f12e2b85a2b0442ea4b2e2472da3f2d2332c9332c12b2b9232b0462ab512a15129933292432893d28137279352712f26843260232581b253562495b24157239392314122c5f2245b21c572145320a562024e1f95f1f15b1e9571e1531d94f1d14b1c9471c1431b9291b45f1ac5b1a45719c531935a18b421815f1795b17157169531614f1594b15147149431413113c5b13457129561214e11a421134f10b4b103470fb430f24f0ea4b0e2470da430d23f0ca3b0c2370ba330b14f0a94b0a147099430913f0893b08137079330712f0692b06127059230504f0484a04047038460303f028370202f018270101f008170001f 15 32767 6 63 11 2047 20 1048575
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV5 0xe65c4b3d661cc198330660c858c710e02c0174ee0d75ae15c2b0d60a2b4426a4b292515211c20840fcdf0bb3760ec1d83836e2cd181af15e0bc1782d2546a81502554467cca5913220440790d21a03046008408810009801 0xa225496134a1a54a104ca0b5aa03569fa5a9f2568f85a848569e83e9e0327582d670259db549d16c9894c991549aa509a2409794c9cb519c3509b95d9b1359ab4d9a345999568f05a840569924598c569835697a458e85a8385697156961368e05a8305695b459623694950969489635095b40951509414094a4d942459393d9316c929549214c92b459245691b568d85a90141911398e131909299034d8f23a8e13a8f9368f2428e94e8e1428d94e8d16c8c954888318c029860218ba4b8b2438a84b8a04388023878318982983021871328903e8603288b528824587a3d871528412a8685e8605285845850448302a84826841328383e8303282b6c8213882256819568125480a6c7d24c8016c7f9607f3447ea447e1487d9447d4567cb56779497c254 11 2047 4 15 11 2047 20 1048575
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV5 0xa2a7a9e2789e2789e26a9866094a49922489224892248922338c2308a621881fd7e1f87e1f87a9e8785e072dc8721c8721ba6a97e5e16a54d424c930489124411042508404f93a8c52748313c410e407 0xfc0bdc013bec1f6f82f5cd522e2a45854992a915152282a57f5daf2a35d542b922d7354aa4ad2d8dab6ab4885a898ad2a8da589b54945a8cad5a55a422d3dc2f6d84f598d672955623babc6f384aaac1bbd82f6d04f55db2a89c54e6ca94a9514a1e817b60277985ed709de416b5425a805f4f09e9ca34b136a52813f5129a9a5316ca02c9465527c9a440549ac75298da8aab4805a878ad348ea511b52d4da547b494f68897d0d277605ed009e760bd2136858a947976812ad1a45a2c7b334aa3222c2844 10 1023 3 7 10 1023 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV5 0xa8a8a8a8a1a0a0a09998989898989898989189888881808080808080808080808080808080808080808080808080797170707070707070707070625226201202 0x5a550b3a5168502d12659f50b327966512000fb9017af69b654dabb1ed912fb1a4eff0bdc613d88177f05ae1096c217d8027 8 255 3 7 10 1023 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV5 0xc9c8c1c0c0c0b2b0b0b0b0a9a8a8a8a8a1a0a0a0a0a0a0a0a0a0a0a0a0a0a09998989898989898989898989898917b7169686160361b11100908080808080801 0x2d8225e054bbc75768dad6225a844ba87972112e82e5b454b604970112de225cc24b946571536daa2dc12db78656b06add285b644b62896b112d4225a64c 8 255 3 7 10 1023 19 524287
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV5 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0b9aaa8a8a8a8a89a9898989891828080808080808080808079785c4a484140392a1309080100 0xc0e9980933041e6052dc024b774e2ec945fc4cba0897b4f6f89adf52dbd24b7b8f6fd1adc454b80897dd32f9265ef4cbd499790f2f2a25b444 8 255 3 7 10 1023 19 524287
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV5 0x0 0x0 1 1 1 1 1 1 10 1023
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_31_6 (Nat.sub p 384)) (cc_31_5 (Nat.sub p 320)) (Nat.blt p 384)) (Bool.rec (cc_31_4 (Nat.sub p 256)) (cc_31_3 (Nat.sub p 192)) (Nat.blt p 256)) (Nat.blt p 320)) (Bool.rec (Bool.rec (cc_31_2 (Nat.sub p 128)) (cc_31_1 (Nat.sub p 64)) (Nat.blt p 128)) (cc_31_0 p) (Nat.blt p 64)) (Nat.blt p 192)
def hc_31_0 : Nat → Nat := unpackHintV5 0xc1c0f60885b0182d7f616bf00b5f4042f60417723ebae0b5d284ae781d7201cb6c245a590ad002d66e12b3007591072c602961c14b070757e852b70855a018ac50b5509229f0954bc3ca0b534df26a5bd3d230ae8c55343ca620b134faeaa7894e39ca81b895cd3292646532fca696a93caa6ae4fe55254aa91693c80ea63b7501b4a70c495c5929227c4d1299487d9743a44818151099a703b91415e7e05e510082700004000000 0x3dd1d3cb13d2ffc13ec43db3ef23ec10bf39d033cb7705d3a3000b0003c1acff20ffc8ff8c12cf003a3005d72c0000b1304d00035d3b000001f6cff41fc4fff5c13ec8c1fff5c2f127c0cfb1dc174e8c002c0000f38c8ff5c8bc238c01554044010010d340001cd74c2c0000505055000554000556f555955514aa5555555555555545bb516aaed556fa5a9569aaa8a8555965a595aa6aa2a2bbb5ba955a5be8a869aa99a5a5559658a8adaa6aaed6d556f55955aa55151555555555555556a916ed45bb55015559944f505885555555514051105bb114880045a44f00008000800556401001000000000000000aa6955404f2a1555591502ec2ec2c122c004b550013c004200800155540001040100000000b00002aa4e40808fa0aa8e8cd4c0b2080c2ec0ec00b2ea80208f001020200aaaa000004020000000000026aa6aa808a8aa023eaa6a6aa80a288a0abb082002cbaa000023c4000028e8c0001000000000000015555665555452a95f55555595555516ed45aabb555555a57d55655555559545515555abbb554546d5595555545455a55555f595555151b555abbb555555aa5557d55955565595455515555aabb5545bb5155555555554e8d51455567d555555554e8d1b45bb555a569aa96659f5a5d75aa5562a8a6a9aabb7578ae2955555556555152a95555556555555151baabb555a553a36565a6575d4d550cca9b4e8eedd5ccbb0ed5401000404000800155541f00041000000000001500555d707d415d5e9d500b12cb00041c2ec1ed5555555954540555555400507c514b2c4505bb0004150000555d70007c40000800000000000000004550220000000000550110550013c000000000695a55656eeeaeeeeed6c2c80069000000000100155900000b2c4f0202c0000040bbbb81a401021055644aa1000b00000000028e8c010000b008f0000000000806a82000000000aa1002a80020000023c00000000400008000000402c0002c0f000000b0004080000000400000b000000003c01400015575c00040000800000b02c00000013c00055000001010200000155540001040000000004fbbbbbbbb 21 2097151 8 255
def hc_31_1 : Nat → Nat := unpackHintV5 0xcd02d9647b1d1f6350ac1e9978d62dbac5a622b323562c72be0f56c20a9a7d4ec929394507409de613905a631e4bb16932892385a3d1445e3889c411046a131b3fc547e030f9061e02439f426fc84d75099d2331a4060264b6d315da02a2324f2a49454114a82132c3e87c73930d32817c542ba7c4f8f88f9f1003e1b89034060628b0a04a104781e050348f05e160a62c0a550051f00014 0xd9e4c63970ced504cccc89dc2cbbb0d555400001555410000154000155540001000000015401001555400100000003d5fce3a3f5dfa7bd7f5553ddf3993f5fd938b5f7695571f44114155056941555d05a554155e9e5751fdc8201573a355d4b1c5fd757638d1144552cb574f738d34ccd11cd12ccb0d1fce74d333732c3535550c51152c38d93f7cb6610b2d559555d550550550040000000055550000ff38c8f5fc8608e3400155407c004034d0000735d300001570f4553a31040004f02488011402cbb02a9513e9556ec00bba6908f8a942ebbbb08f4880100bb165655555066eeb6eeed51f455a500b6eeec07d1080402ec0401540000000015554029a4000235d3820f20001570553a30004010f100235d036fcb2ca03e89a4000002504015400400005555000001aa6940440f255551000a0010000021401900420a00690000f889440103d50155a000b656559541555418400150f40055a10066a0005d721008080f7474f8c4f7c1ccc174d4c002c00000aa069690008000f42cff38c82ffc88bff10b3c238c00175cb100b00b02cd340000d74ec00043ecf 19 524287 7 127
def hc_31_2 : Nat → Nat := unpackHintV5 0xfcaa9edd73c6aa76354e887dc79337c266f10edd025af55b5b076ad12d04ad96153162c60254bacb16a962c59f57924ac2615585a9c1e52a1ca3e2d3f512790b4cc4c940b11d1622c1c42e5481490fa509e4213a8406fca8db489b08c33754606d0b498959202a51a532309bd5120ae217543daa86fd70caaa16d502b2504c54087230ec441b84032c8855a0090360bec40f510180d00060 0x15556a9555555556aaed555555555556a955556a956ed5410000000001555400001015400000001540154002a9103c95440040a6900f8008235d3800055c3d154e8c004040008ef8ebe1a418ceaf625235d3a8cb0fd75f7545575d7d04e8c5545d572c75500005555000400000005500400555500040000000550000555500040000000550040055550004000000055000000400000555500006f36904a8f858e82a50aa942a38ea974e8b0c8d3be3912a22a5d72cba8da5ff8f33385ccdd7450a0cedcb1e1fcd30aaaa00696900080000aa00000aaaa000800000005500400555500040000000aa769410caa2c7008aa00000000aa00aa00066a00008f5d780080a6900f888d74e00001ccc174d4c00000011aa55a445652cb5040550000000055005500ff9d8d74ffdd1d15556a9555555556aaed5555554e8cc15995595554e8cb0d5554cd555655555553b3bb55148e35544552cbbb8d4ffe63f11f55556a9555555556aaed555556a955555955556aaed5554000155540010000000106a956a955845554b2eed5556a955555955556aaed5554000155540010000000155430d54cd11554b2eed6a96a03a81a452aaaa831dde8b2eed4e5655d5550c652c355528a555944552cbf8e5740c8fe5d4cd16a933534103f32816a3a696a0aaa0555555555557ccd55556ececd4e5655d4d43194b0d5694d63555565f06559957d954b2d5 19 524287 7 127
def hc_31_3 : Nat → Nat := unpackHintV5 0xf7827ac23d209e704f38079c03cc05e404f08378403be09dd04ed8275c23ae01d700eb8075c03a415d004e78173c039e01cf00e701730139409c804e2046f8337809b70adb016c0335e05ad04d5826a4134e09a20acf04660332c099404ca006481318198c00c40461c0b0a097f0cbf015f012f6055b4098aa44501cea8b3684131161505ca8005c 0x3d7ffdf7fffd7dffb1fff3d8dff8fc3d77fffd7f3d57fff3f3f3f0e33d750562156955554b2c1015400000001540154022112aa975cb2eaed5555555556a955556aaed65556565d75555547195d5cb1d695a6aa6956a776a9aabb7b75500005555000400000005418255aa55555552cbbb55555aa5555555555aabb55 17 131071 7 127
def hc_31_4 : Nat → Nat := unpackHintV5 0xb31d6212c015608ab054c2a7884e049b052c2a484460c87150a1210140088000f821e433b847508e221bc236066b04c8398042f825f00be016c42c845510aa015402a8054049259240230642107e18ec41d803b007018d0418082d0c5418984110811441e102c405800a0412081c2030205040a000c20006 0x37decf37ea5a55f53c7c7fe3fddfbfb2ffd3d1f4ffff753eef03ff6ffea1f5450944f82d6c56bb5a659546f14d7ef 15 32767 6 63
def hc_31_5 : Nat → Nat := unpackHintV5 0xb9117202e405c80b9016e12dc05b80b7016e02dc05b80b6056c02d415a02b0115c12b025582ab015602ac05580ab014a328444d8c99092e1248548048b150641f853e827c04ec31c84360c6a08d2099c233025f1cb6216422a0a5304a019400268645204ef090312001a2828303c5040e08000a180050000 0x3ffd6fbbfa72dbd9effe3ff57d6968ff54cbf939bf4d3ffcffd7f8b7d55557fffd7fffd7fffcb3fef5fbd7fdf3b2d8b 15 32767 6 63
def hc_31_6 : Nat → Nat := unpackHintV5 0x0 0x0 1 1 1 1
def nh_31 : Nat → Nat := fun p => Bool.rec (Bool.rec (Bool.rec (hc_31_6 (Nat.sub p 384)) (hc_31_5 (Nat.sub p 320)) (Nat.blt p 384)) (Bool.rec (hc_31_4 (Nat.sub p 256)) (hc_31_3 (Nat.sub p 192)) (Nat.blt p 256)) (Nat.blt p 320)) (Bool.rec (Bool.rec (hc_31_2 (Nat.sub p 128)) (hc_31_1 (Nat.sub p 64)) (Nat.blt p 128)) (hc_31_0 p) (Nat.blt p 64)) (Nat.blt p 192)
def f_31 : Nat → Nat × Nat := unpackForestF 0xb203caf12daf125ac04ca5235a2b4ca2a4ca234ca224ca19449e8549ca3a9ca369003c8885c8682485a328594d8592d8583285250852448514484844838447d95076a4c7535068144621366192f61927618176002f600275635d561515615054354531564e9564ba354b23b4b2374b0374a36c4a13849a6c49a54499284702f4702745946439344316c4214d41a3d4193d411364025d402454023d3fa543f2543f04c3eb5a3eb563ea5a3ea563e83e3e8323e3543b96c39351393503915d389353834d383453815636a4535c5635b5635a45349563394833350333403315032a4d32a453293d3116c30b4530456303562e1392d9292d34d2d1362ca422c94e2c9422c14e2a16c2a154298292824b282432804b28043278292703e26b5226a4526a3d269522685e26852268452684426826261322603e2603224b6c2425624156232542226c2216c2216021b4421a44219482194420c5620b56202541f46c1f4601f26c1e95c1e9541e9441e9341e2441db5c1d9341d25c1ca541c9441c9341c2561c24e1c1561bb581ab601a96c1a9601a3481a2441a1481a1441945e1925618b5817c6c17c6017b601715c171541714c1713416b481614c15b5015b40152541514c1513414a5e14a46149561396c12c5612b5611a451184410a5d1095c10951109501023810235102341013810134100340f8440f2560f24e0f1290eb5b0eb530eb510e95b0e9530e9510e24c0e2440e1280e1240e0240dc5a0dc560db5a0db570db560da570d93b0d9390d9370d1290d1280d1240c9410c84c0c2560c24e0c1290ba450b8440b34f0b3430ab5c0ab510ab500aa5d0aa3f0aa330a14c0a1440a13c0a1360a1340a01409a350934d091360912e08a4d0835b083570834d08345082440815a08157081560813f08137081360801707a4e07a4c07a440745b07457073570734f073470725a072560724e072420715a07157071560714f0714e071470714206b4206a4f06a47069420683c0645b06457061560614e0612e0524b052470523f05233051330512b051230504604b510495104933042430413d04137041350412f04043040230401b03b560395b03957039390314102c5f02c5b02c5702c5302a5602a4e0295f0295b02957029530294f0294b0294702943029290245f0245b02457024530235a023420215f0215b02157021530214f0214b02147021430213101c5b01c57019560194e0124200b4f00b4b00b4700b4300a4f00a4b00a4700a4300a3f00a3b00a3700a330094f0094b00947009430093f0093b00937009330092f0092b00927009230084f0084a00847008460083f008370082f008270081f008170001f 9 11
def ch_31 : Nat → Bool := dagCheckNodeV5 m_31 g_31 ep_31 2 3 bds_31 387 (dagTraceF m_31 s_31 8 f_31) cur_31 nh_31
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV5 m_31 g_31 ep_31 2 3 387 bds_31 (dagTraceF m_31 s_31 8 f_31) (cur_31 0) (nh_31 0) s_31 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 64 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 64 128 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 128 192 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 192 256 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 256 320 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 320 384 ch_31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 384 387 ch_31 = true := by decide +kernel
theorem nj_31_0 : ∀ i, 0 ≤ i → i < 64 → ch_31 i = true := fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 128 → ch_31 i = true := block_join nj_31_0 (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 192 → ch_31 i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 256 → ch_31 i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 320 → ch_31 i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 384 → ch_31 i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 387 → ch_31 i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 387 → ch_31 i = true := nj_31_6
theorem lb_31 : LowerBin m_31 s_31 g_31 9 :=
  lowerDagV5 (kn_cons lb_4 (kn_cons lb_11 (kn_cons lb_13 (kn_cons lb_23 (kn_cons lb_24 (kn_cons lb_25 (kn_nil))))))) rc_31 nc_31 (by decide +kernel)

def m_32 : Nat := 0x5555555555555555
def s_32 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_32 : Nat := 0x115151501551555
def ep_32 : Nat := 0x40004000001400000014000014000000540040010404040100040001101010010010000000000000000000
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_15, s_15, 4, g_15), (m_16, s_16, 4, g_16), (m_26, s_26, 4, g_26), (m_27, s_27, 4, g_27)]
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV5 0xd59 0x95c74701f 3 7 1 1 10 1023 12 4095
def nh_32 : Nat → Nat := unpackHintV5 0xd4030890184000 0x1c8fb0000aaaa00004004000000 14 16383 7 127
def f_32 : Nat → Nat × Nat := unpackForestF 0x95c74701f 2 10
def ch_32 : Nat → Bool := dagCheckNodeV5 m_32 g_32 ep_32 1 1 bds_32 3 (dagTraceF m_32 s_32 6 f_32) cur_32 nh_32
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV5 m_32 g_32 ep_32 1 1 3 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) (nh_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 3 ch_32 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 3 → ch_32 i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV5 (kn_cons lb_9 (kn_cons lb_15 (kn_cons lb_16 (kn_cons lb_26 (kn_cons lb_27 (kn_nil)))))) rc_32 nc_32 (by decide +kernel)

def m_33 : Nat := 0xcccccccccccccccc
def s_33 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_33 : Nat := 0x40404004c044c
def ep_33 : Nat := 0x480048000004000000040000040000004c0048000404040008040800000000000000000004040400400440
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_23, s_23, 4, g_23), (m_26, s_26, 4, g_26)]
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV5 0xd59 0x83874301f 3 7 1 1 10 1023 12 4095
def nh_33 : Nat → Nat := unpackHintV5 0xd4030890184000 0x190fb5555002002040000000100 14 16383 7 127
def f_33 : Nat → Nat × Nat := unpackForestF 0x83874301f 2 10
def ch_33 : Nat → Bool := dagCheckNodeV5 m_33 g_33 ep_33 1 1 bds_33 3 (dagTraceF m_33 s_33 6 f_33) cur_33 nh_33
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV5 m_33 g_33 ep_33 1 1 3 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) (nh_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 3 ch_33 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 3 → ch_33 i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV5 (kn_cons lb_1 (kn_cons lb_10 (kn_cons lb_12 (kn_cons lb_23 (kn_cons lb_26 (kn_nil)))))) rc_33 nc_33 (by decide +kernel)

def m_34 : Nat := 0xf0f0f0f0f0f0f0f0
def s_34 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_34 : Nat := 0x10103000501070
def ep_34 : Nat := 0x40004000001020000010200010002000500060000000000000000000101030000010200010100000501040
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_14, s_14, 4, g_14), (m_21, s_21, 4, g_21), (m_27, s_27, 4, g_27)]
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV5 0xd59 0x92864301f 3 7 1 1 10 1023 12 4095
def nh_34 : Nat → Nat := unpackHintV5 0xd4030890184000 0x184aafb55000010000204000200 14 16383 7 127
def f_34 : Nat → Nat × Nat := unpackForestF 0x92864301f 2 10
def ch_34 : Nat → Bool := dagCheckNodeV5 m_34 g_34 ep_34 1 1 bds_34 3 (dagTraceF m_34 s_34 6 f_34) cur_34 nh_34
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV5 m_34 g_34 ep_34 1 1 3 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) (nh_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 3 ch_34 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 3 → ch_34 i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV5 (kn_cons lb_2 (kn_cons lb_6 (kn_cons lb_14 (kn_cons lb_21 (kn_cons lb_27 (kn_nil)))))) rc_34 nc_34 (by decide +kernel)

def m_35 : Nat := 0xffff0000ffff0000
def s_35 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_35 : Nat := 0x1150000015f0000
def ep_35 : Nat := 0x4a0000000000000000000000140000005e000001040000010a000001100000010000000115000001500000
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_12, s_12, 4, g_12), (m_16, s_16, 4, g_16), (m_24, s_24, 4, g_24)]
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV5 0x2b0ac2b0ac2b0ac2a1a82a0a82a0a4690a06719c2709c270986429021369d644ccc7288a006401 0xe240e944e250e350d824a92b9123d1498921581eb951a1398131c9296921c026501ebb517a32b13e6932ac5ea352995e945e8b5e83527a52715e695261455a4f52434b4e43423a4f32432943212b1923101e0812001f 10 1023 4 15 11 2047 16 65535
def nh_35 : Nat → Nat := unpackHintV5 0x6380313138980c3c261613060b7e0abf005f20ef6077904bb42dd40ee2116c0ab50259822c70b6203afc2ce33a17b4ef3968ddac5052972773b282708d68008c0000 0xffa17bf6fe39ff5fe148efe095400cc00a0000000040552aaaaaaaa910a2910a2ce846bce95b22aa9d5e68352d15054ab32f5505b6568896abd74d0556a44aab5f4a80aad4880068015401540000004245aa415564155aa509aa0046905941522002212 17 131071 7 127
def f_35 : Nat → Nat × Nat := unpackForestF 0x9944835058244149392938263351313e2c5e2b52295e245e235e23522252215e215221451a4f1a430b4e0b420a4f0a430943092b0923081e0812001f 5 11
def ch_35 : Nat → Bool := dagCheckNodeV5 m_35 g_35 ep_35 1 1 bds_35 30 (dagTraceF m_35 s_35 7 f_35) cur_35 nh_35
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV5 m_35 g_35 ep_35 1 1 30 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) (nh_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 30 ch_35 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 30 → ch_35 i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV5 (kn_cons lb_8 (kn_cons lb_12 (kn_cons lb_16 (kn_cons lb_24 (kn_nil))))) rc_35 nc_35 (by decide +kernel)

def m_36 : Nat := 0xffffffff00000000
def s_36 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_36 : Nat := 0x115153700000000
def ep_36 : Nat := 0x1422000000000014002200000000010404040000000001101032000000000115150400000000
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14), (m_15, s_15, 4, g_15), (m_16, s_16, 4, g_16), (m_20, s_20, 4, g_20), (m_22, s_22, 4, g_22), (m_25, s_25, 6, g_25)]
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV5 0xba857406e60dcc0b903700ad62d9c4b2855a2eae1d503a9835206963d1c4a285430a7254e01998b300e562ca0393052212363c6818a8b120e1a2bfce7b90f605e61bac86e1ecd3d8a430445c90af293a926834a0c8e19142224140907d10ea41aca2ca4560ca031286230845048028ec513a823100310001 0x80934800347f8347f036752427ea58742407d36078a6073a507e24870a407623e732326f13e6d03e782607da387d4517925177a5075a4e72a427ca3a7c2366e94e7b9366c84e7b036722507aa386701071a507a2386681079b497946078c517835177b506e24e7714e709426c04e76b5e7534e7625e75a527513c660207494c658207445e73c527335e72b527234971b417115e709527013d6f935650206f25e6ea526e1526b84e6a8426d92e6b04e6a0426d25e6ca526c1526b84e6b0426a94e6a1426982e671246903468a346813466924678346723b66a336613b65933651236403e6481e6401462c5e5c25e63945630451c81762b4e59a506223861a506115c609506005c5f8505ba5e5925258a504a14f5f13f4893d5e9375e1353184f5d83f3003d5d0375c8351c0175b34e5c24f5ba434812f429272f82f280271b8175b23c5a9255a0251b01759b495934358b414793f581272f03f578271a8175725e5415f5315b4f1574d153569253e85f3c05b3805736053560252101f1f01b1a0171301355a5e5395f5295b4e9574c953551253e05f3b85b3785735853548252081f1e81b198171281348b415423b53a334713e1904d2e83f278372302f5334b52b435214e5193c5135c50b51503504fa504f23b4ea334e05c4d8504d34b4cb4346a4e4c14e2e04f270472283f4b8184b0154a8144a45349b5f4935e48b524825e47a524715e469523d85f350532d84f260431783d4603b45837450352001d150154481844015438144345242a5e4194d3d05f348534204d4194e4113c2d04f2584314825408154025e3c85f340533f8253f015303413ea3b3e2331914d3d93f3d1373c92f2b03e3c34b3bb433b04e3a83c3a35c39b513935038a503823b37a333715c369503634b35b433524f34a473423f2a94e3384e3302c328263202431c533135f30b5e303522fa5e2f2522e95f2e1532d94f2d1431793d2c93b2c1372b9352b05e2a8521e01a140162a02c298262902428c522825e2795f271532694d2504d2624f25a43139262504e2483c2402623a5e2315f2295322125218262134b20b432024e1f94e1d0151f34b1eb431e14e1d84e1d0261cc5f1c4531bb5e1b3531ab521a34b19b431925e18a531825217a4e1724b16a431624215a331514e149421404e13842120101334b12b43121241184e1134f10b4b103470fb430f24e0ea4b0e2430da420d23b0ca330c14f0b94b0b1470a9430a13f0993b09137089330812f079230704f0684b06047058430503f0483b04037038330302f028230201f0181b01017008130001f 15 32767 6 63 11 2047 20 1048575
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV5 0xb02c0b02c0b02c0ae6aaaa2a8aa29aa2a889b24c8ea2a831f3789cb6e9b86a99a5b96158159561434ad284691140900400dd360c3300c0300b92c4b026c831c854140501084010032088200480900400 0x9c8349c1349b8349a249992419b23b9aa339a46099a6c9816c971609946098a6c9796c969609812b979239723b96a3396134958349102c8f824950349082c8f024949449404493d609315c9285c92134918349123b90a33902428904e8fa3b8f2338e93b8e1338d9238883e8d46c8d3517612d8b9256d0167593d8b1356c8168aa448c9446b8148a2446b0248c4528ba5e8b2528a9528a132898368901688814881518693d885608625c8795c8735e86a5e86152859446a9246a1348512484834750247524284942832348413483b528315282a34821348193481136 10 1023 3 7 11 2047 20 1048575
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV5 0xb0ab9ae2aaa86a0a82a0a82a0a82a0a827d98e4b9223386e1880deb7a1e8785d2741d0741c26c9b065174589524d11b4610a3e8ce304c02e4b828c8b220731c07013448120481043908c200801204002 0xa1b6cb2a60b22608d36cb1a60b1260b293fb2137b183fb10377d017b083d7c0357b815b013d7c1357b016afa52a71528281daf252960528081aaea52ad15a68811ae2529c05a68012ad934ad234ac934ab249aa241ac23baba33ab460aaa6ca906ca8060aa460a9a6ca886ca7860a912ba8923a823ba7a33a7234a6934a5818a4014a6134a5018a3814a5a3ba5233a0a4ea4942a423ba3a33a013ea303ba2833a2023a1c6ca1b517602d9f0256f0157583d9e8356e815a1136a0815a00149fb529f25e9ea529485285842938519d83d9e45e9da5e9305275142850429d25292052 10 1023 3 7 11 2047 20 1048575
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV5 0xac562a3509dce2632990c8233188c46230ee70b65b0d16832590c15ca8d40a0502653091482250280401e4e270381c0e070349a0d068309649433180880800000000000000000000 0xbd350b9a50bd248b8a40bcb40bc150bb950b6020b7a4ebc236bb14eb8942b704ebb836bb250baa50bab5cb5810b9b50ba144b9c50b8950b9134b8b50b8350b7950b7a50b7150b7250b6814b6824b6128b484cb3814b593cb404cb301cb503eb3032b4839b4031b3829b3021 9 511 3 7 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV5 0xe739ce739ce739ce739ce7338c6318c6318c6315a454842108421084080000000000000000000000 0x2fc14bf092f84cbecf2f64cbe0e6f631 5 31 2 3 9 511 18 262143
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV5 0xe739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cce318c62b48a90842040 0x18205304926024cbfc99810f3001cdfc31 5 31 2 3 10 1023 19 524287
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV5 0x0 0x0 1 1 1 1 1 1 10 1023
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_36_6 (Nat.sub p 384)) (cc_36_5 (Nat.sub p 320)) (Nat.blt p 384)) (Bool.rec (cc_36_4 (Nat.sub p 256)) (cc_36_3 (Nat.sub p 192)) (Nat.blt p 256)) (Nat.blt p 320)) (Bool.rec (Bool.rec (cc_36_2 (Nat.sub p 128)) (cc_36_1 (Nat.sub p 64)) (Nat.blt p 128)) (cc_36_0 p) (Nat.blt p 64)) (Nat.blt p 192)
def hc_36_0 : Nat → Nat := unpackHintV5 0xce60b66e0533205194050c7d236368831704586c4cc20166008fafc4417ce14bc5225dc06ae20c16e828b690b5ad07acec7d66c0ab162057d8dab6c8158036ab80855883aa00c54bc44a124c4dfa9a5a95523a9a8f429453a6a1297504c487e1453d11f9d5534e04a66ab5732e27983938b7ca05754928f2b9335448fe9c4324d1efa98e215c6729e2eb4e14da80949243f6ae1aa510ae27041d54164aa05f530082780004000000 0x3ef2c8f5fc85aaa5a080ea96aabbb2ca7731ca11a555302cc57654e5657c305d8e7d0cd5e8d6d56eeec15b656b9595bf4bb03178d5b555005595a5657c2c3178fcb031303532c597554e654da59555555f5302ec55a657e65555553332c373331d8e4cdec936775330bbb0a0cd103b5571fc720815e9e55550057555565568c3f0c410a3536aaa802a94ea999f2c4f61155556ed554ccecd55555555f5555b2c55115a2256013c000000000001540400010096020000801913c14055044005116ec1550555545156095994a154100004f02c000100000400155000008002550000550513c056c1000bb0bb055115546c9622aa8ac66ed6eeed56db565aeba9900013c000040000015400000441540000088154000b2c04f00002c000001540004b00102580008b00201912eec0154112582219002c000f0000400000002c01000002c020000b000003c01000000000100000008055551515556d152ed5f5555555555555aab965555556ed5f55555555445455b6d1555aaaa5595665554545555bb4551556ed55557d55556555956aaa956555556ed555f555555511515b45556ab965556551155d5b1001ec2ec1541f05001705079e2ec5dd001100005507c0000404000000115400015402000100000000000001540001f0050008000177451544401555401f05055555055b6c005502ec555595002c00000010000001540001f000b500000201774004000154000001f10100000004550000550202a968a8a96ab8a8bb5596955b56f5a56aaaa5a555555bb5555555bd56aaa955555115156db4555565551515556ed154555bb5555555555559556faaaa55596a5abb5556da55beaaaa5a5aa88a8aae16aa5548993aac8003b0bb0a034d2ecaa0bc28008c0e3800880002a80002a82f0000aa2010000000400020040000000000000a00040002a80002f0038e28aa2200aa02ecaaaa00bc282aaa99aa0aabac26a90000b00000004000000a00000102a80002f000b38e0020000aa0000aa000000bea88040000001000855555bb555555555555445456d1555538e38e5bd5565a96aed959d75d7655aaaaa5be96956a88a8aae2955b5bb35530c32ecec59975d75daa558e38e3955a5955556ed5555555556aaa95565555511515b4559bbbbbbbb 21 2097151 8 255
def hc_36_1 : Nat → Nat := unpackHintV5 0xc3a798387b02895f422bd03177062e90a5c716b4e815f552a9aa529549f6b934552630b4b81c91ca9181722a8b44e0e882350d462150b40a407c0a8eb1a1bdb136d1c6c42cd10f1961830c405da7cb7089678d2c01e56040a94594d0b278444b27c91c910dac1f54c392b069520c619180182e83054d08a1901361a22a843ad50679c0ab4813e302505837a50513c08c2c0f050141400050 0x1015400015540142cf323e3f323ce8ddff8d20ffce323fe3ff2c4ff8b1145156cb155568894004000154000154000154004000154000154000155545156eecb155556aa21555556ed555555556aaa9554004000154000154000154b3c4f2cf13e355555555555bb5555aaaa55555bb555555555aaaa555ff8b23fc8ff97a5dff825ffe217a82aabbb2c75da1155555bb55555555aaaa55555702dc5575d75d959555569596a5abb96777b7956aaaa95abd998f8e3632f8e22ab2c75da11a8ea8cb0d768e096bbbba5aacbc82096280005a0f2009d4fd73bef4d7e8d93f5fe3f4d92fe335fce1338f37522b1c7337b71133a28f35bc50aa03956a96820a800440001540001540001562580002a80000019aa80080002a80002a800002a8000200009d7680be64048b2c01202f11fddf7d07e35700001c0000d34cffe358b5c2c8b5996280035da0f2008c0080002a80002a80002aaa58c0b729e91280020084001d76a6421c4f5ffd13e37500b0001c0000d34ce2580002800019abd2c4ff123f555504169755555bbb2c51153330c5 19 524287 7 127
def hc_36_2 : Nat → Nat := unpackHintV5 0xf101ddfc4baa2b74d0ee8825c655b7c216d546d58a5a11432e286364cc1ca179152e29f5a63eaf8a9574fa9f1f51a489f2853610a648f4c01296c292ac5a45a04615486ea903551efae3b5547542ce7071b92a3445c6722ccc83989202e854568d0a0d893a8e26a16498788d0c10a201f53e3ac7c71090dc8b1ae1631888581609d2610e581d490344c8582108f420caa8124e012a40004a 0x3d57f1574511155b1c5757dd5ce397fa8fc68e144866ac31d368eaf3a38c12cb13c2c01412820053eec02ed5556aa80004005500005500005540550004014043c0e3978096000801d368083c230400400550000550055110f01400055155962aa0400000000540000a80190550040450010fa425802021680083e0000b00b100075d2ce38bb1d40001c000e39ec35000074d300030000b00b100075d38eb01d40001c000e39ec035000074d30003b3dc4f5fdc4fff2c4ff4b1145156cb15446aa98004000154000154000154004000154000154000155545156eecb155512aaa9955556ed555555556aaa9564004000154000154000154b3c4f2cf13d755aa55aa555bb5555555555555bb555555555aaaa559ff4b13fc454155bbb2c51138e55555bb55555555aaaa5555554c0b316555538e38e5a55555555bb5555555554ccecd657d554f5d7571f5d115b2c511538e5d55cb15d38e055bbbb556c7c4290551400050f100a5453dd5f141541da555504295f79cd2f43773541b0c113333b373001100005500005500005540550000555500005500010000550000055000055000040001407d5538e0112cb0101f094c000035d030007355140050f10038e5c004000154000154000155554c0b30514d54001004400155410e3ac0350000074d300073 19 524287 7 127
def hc_36_3 : Nat → Nat := unpackHintV5 0x9180a430690c0242028f8223b068dc2234068c41a30028c0022d068a4221f148505a032280c02030080c0202027fc19ff007fc01f80e7d811f4047c811ee087ac19e60a79011e30277c21db0875431d20673821ca0871031bf0a6ec21b7086d411b2066c801b0046b811ae006a429a30c67829970e64c21753c5b441474c48531023e36150ac582095056580b1500058 0x22c196db02042e55ff2f7efcfd5bb6a65552dfd3b4bf3b0b9b3cbcbfe7df1f1ff67c3c7c47d33f7fcfffd3bf4fd7fffffffffffd55555554004400500f1038e5e5800880074da00f208c43c0500001552aa001000055000055000055000100005500005500005555000000100005555000000110000550000550000555500000010000555500000011000055000055000055 18 262143 7 127
def hc_36_4 : Nat → Nat := unpackHintV5 0x90024008f0a3c08e0a3428c0a2c2891210a8211f887831d087211c046e11a4a6901a406711944640974e5921602561154253114444b3120646110883c30e843528d023308cc03300c442d20ac426287901738582150854011203480b1024408081c2051014005000c402080800200004 0x547fe3f5ff631fffff8fddff3fdd77fdcbbeff97b6ff3d4feffd55aa5f3fd7cfeffd4fdf 14 16383 5 31
def hc_36_5 : Nat → Nat := unpackHintV5 0x83020c083020c083020c0820a04281020408101fc47b21e447901e027709dc07701d447121c407101c407101b866a219c663218c063018c0630174c57315825509502521134a4b111c84130f483b10e443710c8a3200c803010b842c1098c23188441d205cc151040a0e1024a0140002 0x27feee7ffdf15bc6bc8d7f11ff5fd7fd5c7ffffd7fff2cdf7fd8ee7fcfffa95569 14 16383 5 31
def hc_36_6 : Nat → Nat := unpackHintV5 0x0 0x0 1 1 1 1
def nh_36 : Nat → Nat := fun p => Bool.rec (Bool.rec (Bool.rec (hc_36_6 (Nat.sub p 384)) (hc_36_5 (Nat.sub p 320)) (Nat.blt p 384)) (Bool.rec (hc_36_4 (Nat.sub p 256)) (hc_36_3 (Nat.sub p 192)) (Nat.blt p 256)) (Nat.blt p 320)) (Bool.rec (Bool.rec (hc_36_2 (Nat.sub p 128)) (hc_36_1 (Nat.sub p 64)) (Nat.blt p 128)) (hc_36_0 p) (Nat.blt p 64)) (Nat.blt p 192)
def f_36 : Nat → Nat × Nat := unpackForestF 0xa4924a303ca0839a0831900248e93c89039890317da487cb40782367803677a507635c73944734507313471350703506ea506ca5067824671286613c6503e648396483164829648215913f591375903f590375883d5813d5725256a5255a525525253934532345313450a3b50a334fc604fa6c4f4604f26c4e92b4e9234e23b4e2334da344d9344d1344c23b4c2334b9424b23b4b2334b03b4b0334b02349b5147136470154701445b5245a5e45a5242c5e42a5e402523c8343c1343c03439a3b39a3338c6038a6c384603826c3792b379233723b372333693436834360343594435844355603515c3505c349343483433a3b33a333324232a3b32a333293b3293332923313512e9442c4522c25e2c2522c1522c1322b0362b0162b01427d602795c2735e2725e271522694426124249422313422b522295221a342193421134209361f9341f8341f0341e8361d2581ca481ba381b4511b23a1b2361b1361b0361aa381a23819b491946018c5118b5118b501894e1835e1825e182521793c1714c16c5e16c5216b5e16b5216b4916b411695e169521693d1693515a5e15a52159521512e14a5e14a52149521484e148421414e141421402e1383413234131341303412a3b12a331293b12933129231281e1201411945118451134e1123810a501095c109501085c108501013f10137101351003f10037100350fa4f0fa430f23c0e9250e8250e3490e3430e3410e1270e0270da5e0d9250d8250d25e0d1250d0250ca3b0ca330c34b0c3430c14e0c13c0bb5c0bb510bb500ba500ba3b0ba330b85c0b8500b34b0b3430b14e0b0180b0150b0140ac530ab5f0ab5e0ab520aa5e0aa520a95e0a9520a83b0a8370a8350a0180a0150a01409c5209a5e0984d0914e0913c0901508a5e088250801507a3b07a330793f079370792f0734b073430704e0703c06b5c06b5106b5006a5006a3b06a330695c069500634b063430624f062470623f0604e0602c060260602405c5305b5f05b5e05b5205a5e05a520595f059530594f059430593b05937059350585e058520502c050260502404c5204a5e0495f049530494d0424f042430404e0403c0402603a5e0395f03953039250302602b4b02b4302a4e0294e0234b023430214e0204e0202601c5f01c5301b5e01b5301b5201b4b01b4301a5e01a5301a5201a4e01a4b01a4301a4201a330194e019420184e018420134b01343011240104e00b4f00b4b00b4700b4300a4e00a4b00a4300a4200a3b00a330094f0094b00947009430093f0093b00937009330092f009230084f0084b00847008430083f0083b00837008330082f008230081f0081b00817008130001f 9 11
def ch_36 : Nat → Bool := dagCheckNodeV5 m_36 g_36 ep_36 2 3 bds_36 387 (dagTraceF m_36 s_36 8 f_36) cur_36 nh_36
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV5 m_36 g_36 ep_36 2 3 387 bds_36 (dagTraceF m_36 s_36 8 f_36) (cur_36 0) (nh_36 0) s_36 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 64 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 64 128 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 128 192 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 192 256 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 256 320 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 320 384 ch_36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 384 387 ch_36 = true := by decide +kernel
theorem nj_36_0 : ∀ i, 0 ≤ i → i < 64 → ch_36 i = true := fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 128 → ch_36 i = true := block_join nj_36_0 (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 192 → ch_36 i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 256 → ch_36 i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 320 → ch_36 i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 384 → ch_36 i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 387 → ch_36 i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 387 → ch_36 i = true := nj_36_6
theorem lb_36 : LowerBin m_36 s_36 g_36 9 :=
  lowerDagV5 (kn_cons lb_14 (kn_cons lb_15 (kn_cons lb_16 (kn_cons lb_20 (kn_cons lb_22 (kn_cons lb_25 (kn_nil))))))) rc_36 nc_36 (by decide +kernel)

def g_37 : Nat := 0x1151537015f177f
def ep_37 : Nat := 0x4a0248000014220000162000140022005e006801040404010a060801101032010012200115150401501440
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_10, s_10, 4, g_10), (m_11, s_11, 4, g_11), (m_12, s_12, 4, g_12), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14), (m_15, s_15, 4, g_15), (m_16, s_16, 4, g_16), (m_17, s_17, 7, g_17), (m_18, s_18, 7, g_18), (m_19, s_19, 7, g_19), (m_21, s_21, 4, g_21), (m_23, s_23, 4, g_23), (m_25, s_25, 6, g_25), (m_26, s_26, 4, g_26), (m_27, s_27, 4, g_27), (m_28, s_28, 10, g_28), (m_29, s_29, 9, g_29), (m_30, s_30, 7, g_30), (m_31, s_31, 9, g_31), (m_32, s_32, 7, g_32), (m_33, s_33, 7, g_33), (m_34, s_34, 7, g_34), (m_35, s_35, 8, g_35), (m_36, s_36, 9, g_36)]
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV5 0x85430a06111c20183c3060e0b0c12281c5028a03140037f46fd89f81bec27cc6f889eb33d037946f281e313c037746ec91d713a837484e809ca338e37144e189c1137c36f42d5c996ab10e5b38aa6136f256b46267f68f169b9532a45dbcb249529281246cc8258e50176a2834427065009980d3001c8001 0x1652a8b2164558b72a651163268b117c5849a2b85f95a2ecb015457c9a2b25d95e2d8ad97e5749a2b893d5b486ad24f56523ab1599578dcab26b556b3aa8d89534d4a9469544b22a11654f2a89d94e53a38a9a5f14c8b2a59544e8a727a5b94a288a4c6f52233a785b94728ca3144514252891f9402eca194450a3f27e5d941288a034b4fda1a7d1b93d6d69e3634eeb5a7558d396dc9c469498be2485d1372c89b4594d4aa2691c5332f89296c4ca2ca62551212dc981444be37a5d19d202dc969464b0a22561292a8fc919764a4a22511f9272889346d49632a49175236969146e485b5a40d8d1f6dc8dd6e4723520edacfe6c68f359391379aa9acc94ce602634752a92e8fc884664096b1c4b189e504412661892b09491a395b90fac48dc5e43e2e9fad8d1a6968cb493b1a09c69bcbf4c658a4d46125a2e91d1648a4b23f21d198e058d15296201330c09584848d10ada88c52451b09f8d4d134da7125f2f92992a8fc86466891601bca987e4cc2f2561192343eb5223599108bc87c5d419b59f6d8d0e69686b493a5a09c29bcd44d6642672f53195c9350c49685a47429229288fc854664016b1b8b18b85644e2a28494b0f89985c4ac222468404a41eb7a0d58cf78c482b5f411af206d5cec6a47bb4d3753797898cad4be5425b2812b93a94c9147a8123b4051ba008d46d2c62d95b134a99fe4ec2d256109233fab79fb5acfcace7dd633de351f4d7cf96bc7c3573a5a91eed34dc4de69a6b3153397698cac4be53a5b27d2b93894c8e47a7b23b3d51b9e88d47f2d636163168ad89854cf32761612b080919e40e8f16dc78366365379a49acc44ce5d2633bd1a8fc5ac6b2c61592b07c919dcdbced6dc7636a3adb39d4d98e96c46c26f3453598699cb94c64523d3a11d9ce8dce646a3e96b1a8b19ca4ec2a2560f123392379c71ace28ce70c633822d9bf164de8ae57451375b59b8d8cdb6b66d359239a89b2d2cd86866826a30933184958cf4aa3e16b1a4b19ae56c59296259430f4999ac168d5ade6a56334e319a516cd18a66836e33d3319c978cd49c34163160ad89454c3c2866646f2c63499718cca8c264c5f32229922da4c76c663361315a9988d2cc36866126e2dd36984978b84a46096319ca98ae52c492861d933302b797f5acbeace5ed632f23597718cba8b65cc532e1b316e9b8b64bc5aa4e1ecb58cc58c562b6241530e8a19684a0b38de5946e2c63516119caf8cc574622b5b5958d8cab69655349229a08f45ac652c65494b0e4999511aca78c65326e29533148938792d6321630e0a19464a0a2ad450d62281b593ed8c9e6a24ca5d1e0b58c658c372664ec6b272319369b89a4cc4ca5e261270ee5ac622c61b14325eb792d5ac95ace4a56324db7924db8916d44836723db311cd888d6be4635e22dab914d48762d630963154ad88e54c892764456f21eb590d59c85ac64226e20d33104978752d630163150ad88c54c81ade405631fe318fd16c7d8a63e36f1edb18f4d7c796b63c3571dda98ecd3c756863a15e1cca70e44d871ade3856b1beb38dd58c6d8d6364631ae2d8d514c696de3436b19db38ccd8c656be3235b18dab8c4d4c6169e3034317caf0bc5385d26c2e56216e358b518c596de2c36b15db38acd8c5569e2a34314cb70a45985129c2813613eb709d5884d8d62646312db7894dac496ce2436311da788cd0c452dc2216610ca70844d841ade2056b0feb387d58c3d6de1e36b0edb3874d8c396be1c35b0ddab86cd4c352dc1a1660ccaf0644d831ade1856b0beb385d58c2d8d6164630ae2d85514c292dc1416609caf04c53825ade1256b08eb384558c218d61046307e2d83d14c1d2dc0e16606caf034538198be0c45b05e2b82d14c156b60a35304da5824d0c114be0825b03d2b81c94c0d49e0624b02d2381490c0947e0423301cad80c54c052960214300c998044ac012460003f 15 32767 5 31 11 2047 21 2097151
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV5 0x9953065ccb192922639c5b8a310a1cc2a84304a04bfa7f0fa9ed3ca782f01ceb836f2d8da933b646c65852f35a8a7d41a6b4b49451da2a442864fe1f13e0788e59ba362688bb14d258430798cd14a2103904d0580840c803 0x3ac511c426cea944750b23a64d1d28e6e8c59740aa38c539cf268e767073630b985b1cb6bce295e7289a392511c72dce413471d19b8c97dc54a6e245b6bcae3504d9c32a8e117c69c9b382511a626cdf3796949b380511a426cdf9446fab8b7ad79ae2dcd615e6f09a3771c5ba2f8d594e68ca2373165b82a8d514e688a236e4d1b6cf0dae706d0b6366d79a92bcd91346c4a235a5b9b0268d7d6e6b935b5a8cdac4d6d5a676a92fb5294da8aded3d6769a35b4b18da48b6d1a626892d32ad0da12acd005a67e3633c5118f26cce9446389b3385919b6d8c815e6689a3335c1982f8cb934658a232b9c9946d8c917e64c9a3248cd916dcc826b63e35b1d18d8d6c4bf34f5eda1af4d0d8c288b613662da5b14d1d8928cc41445ac9b30e129868d2bb97c5ccba30a5917029cc235e5bcaf2d251183268c1471604be2ec5b16e29cc035e5b4af2fe4d17ecfcbec7e5d4bf2e45d97c288bde7e5eb392f2df9742fcbc1345dd36aec9957547eba2335cd2eae48fd716dcb826f5bd35adc99d6d4c6b646b5ae31ad4d89694d4b416459caa2cc5f1582b8aa936 11 2047 3 7 11 2047 21 2097151
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV5 0x8438228027d37b27927727707527326b86a16a06a067367066161554d5224f34d24b24834714704614424223e43b33653423222d52d02d02a32732432221f31c31c01b11b01a11a01911901811711611601331120d4085071070043031021002 0x4529f2282e10e92889daa4384a2264890d928889ba44ad121a25112244864944469121825111351885364415b9f38dcf436e600a9c3f17e1e8b70ec5787229c36d6e1a6a70cb4b861a1c2eda5f38f90b371851b1be71ba0e8e50ab547c5a741cd36082b70a57783a3d426db6126cb08b5d841aac1ed51f269d0734d748bdc0e56e0d2770603a82dbf414dda096dce896b6e4b1c111ee078e7032448049440ad12044890012880c2d404dba016b7003537f5b0b6c585ff6d2fe361738b4b6a585ffce0ff36c7c936bfb9e1fcce0fdb6c7e9ae3e29b5f96dce696b7c9373f0911f14dcfba467d9223ea52df4094f9c6e7c9b5be2d8df06dce596b6ccb1bdd5e9ef6c8bf1517bb3f3dad51eaac4f637c7acb83d59d9e96a8f1b4e5f4a1bd0df1e86dcf3c6e798b03cadb9e3cfcf22645eca8bc75b9e24a8f0b7c7813e3b6971df2e0ef2567752a32a5a57a2c2ee05a5e4a1bb7599da8dcca159764b23b0551d26deeb944 12 4095 4 15 11 2047 21 2097151
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV5 0xa43a319f49d29769438d78c18758077c47846cc6666606516505f65f05e15e05b35b05b05925905815715525505415315125015004f14e14c24b14a14554323c73483132d42a32912722432402131e31c21931631330e5095072070061024002 0x4ecd727c4cb36a359edaa4f4df2794fb362359e0b849e9e6774ab09a6d8452ece68e549256979239a81c4ed5ba4e4d6fd2559d536c249766f46b3a16052095a5c48e690710725f9ce374e49b98b2c7359499a0244231ba718c7384629bdb331458e6e287338389b6b7cd959e254c502a5a835b7bead8e6b693330489a9af4d2d5a4b4d71a2678312fbe894e6847333a3561ca9ccc4e5452569592392935c5e99e654b73225751095a5448e636c52426b8b533cc496e614aea112b4a091cc0df2606dd23a6b97d1a4bcd8a464d52e4688a6324555f25d2e12b868972b74b65c2560b12d3649543430c54e596c921265961b24a81a2578b32b455955acc869aa542b329c698f13249f1c6528b323c519452b47c9524049d2805a93f38c9d1ba478c520a6e93523498911be2e32584a92a3f4849da494892447e91e3948cd1245489222568852a48616a4269720b6366cacc8158dbd2c6c21538e9b8c66d663f6931bb638c9acb325663eaf91eb598f23e470dc63b6931d5718e5abc585c638ac6dd963608a9c6f5c6366fb1ab7c889304680ea33ae5195708c5bf460df22f6dd1737c8b5b74591c62b6c8f9a648812e43e4a22a4a90f128 12 4095 4 15 11 2047 21 2097151
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV5 0xa4148279cf09c3382704e09c1382704e09c1382704d19291ca384348610c2184308610c218421841081f9bf074ad91a1331660c4980b00600bc5692b24ac7d8f81f0386610b11241e6384340420440800880100000000000 0x29c6cb4db55a681d532d52960914c17ca48b652e512950914bb66a501c52d1ba958cd4816ea50a2526df2926cb48b55a401d4c0dba534d71ea6754895a7048df3ac54036b9f1b1c5698a8c8a8f723f78d19aa04ad3624747928a3ab629c4ad342473cb537851951714a786a72ea5f8a129bd68fddf46746c6da323651291dea47f45960a1825514966874ab4285894935c7699d4c25699123a2a2cd0816289ced44351a1da4d061227e6d73bb6389d3150416286acd42b4994135d089268348aee233680acd04526816c9402659fdaa4fc9559f2b33ea6d 11 2047 4 15 11 2047 21 2097151
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV5 0xd8d1d0c9c1c0a4a0a0a0a0a0a0a0a0999189888180808080808080808080808080808080807978787871707070707070707070707062442b280c080808080100 0x560592af6c957364ab537d589aeab4cf55263aa522550df2a748953348a96b8548dc2a228950048a8cbe5385b2a12894f848a89b7542d9a9e0715046ea7e335345ba9e2894eb7c 8 255 3 7 11 2047 21 2097151
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV5 0xb8b8b8b8b8b1b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a9a1a0a099989898989898989898989898989891909090909090909090826b53341b1818181811101002 0xb0944b0768b0370aff48afb64af154ad858af55caed44ad448af239aee35ad038aea3fae63bae237ade33adb49ad745ad144acd44aca4fac643 8 255 3 7 10 1023 20 1048575
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV5 0xb162c58b162c529509d3870e1c386ad1a3462c183060c16a950a14254268a91204080d183060c0c102040810204081020408040000000000 0x2cc27365838b389dd9a4cecc6a965058b2d22594526c9ac964d7cabca0d90952c64b963848af8acd5c546c74a963160b112fd8b192c428961a44 7 127 2 3 11 2047 21 2097151
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV5 0xb9b8b8b8b1a9a8a199989190909090909089888888888180808080808072707070696868686868686868686159514239382a0500000000000000000000000000 0xb75a5db8d96dcb016db54b681c5b4df2d9af96c124b5da9dac94ed52d969838b481c5a20e2d427368038b14b5da9192cf09169b6cb49b25a2d72d06a967939 8 255 3 7 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV5 0xb85c2e170b85c2e170b85a6c360acd0e570c80be5e2f06a2b5347531180c06030180c06030180c0592c160b05828940a050281248240200e462291088040190c0602209008000000 0x2ea07174838ba01c5dd1d2f068973848bb6325ded12e609178361bbdb05dcd46ed6a172848bb1b45d6dc2d34bb68a4da8095d2c48eea4bb6924dba4a853e4ae952477425ead8a9da2d7ae76a773352ad4a9dca4cecf6bf65353b902c5c8582e309171a54b841c5c4d7ee148970264b65225be122df4a96f37c 9 511 3 7 11 2047 21 2097151
def cc_37_10 : Nat → List (Nat × Nat) := unpackCursorV5 0x848180807d797571706d6c6c6c6c6c6c6c6965615d5c5c5c5c5c5c595858585250504d4942403d3c3c363434312d2624241e1611100d09080200000000000000 0x17e838bfd245fed32fe4617f344bf4a65f89e2fc6f97da60bedba5f40e2fa2d97c95cbe41c5f00e2f96c97c354bdc1c5ee5b2f62b97b038bd41c5ecd92f56a979a45bc8245e897ec947f7884abce3e590d52f28d978960 8 255 2 3 11 2047 21 2097151
def cc_37_11 : Nat → List (Nat × Nat) := unpackCursorV5 0xb19000000000000000000000000000000000000000000000 0xc063cc0264c026c 3 7 1 1 10 1023 20 1048575
def cc_37_12 : Nat → List (Nat × Nat) := unpackCursorV5 0x29 0xc0634 2 3 1 1 10 1023 20 1048575
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_12 (Nat.sub p 768)) (cc_37_11 (Nat.sub p 704)) (Nat.blt p 768)) (Bool.rec (cc_37_10 (Nat.sub p 640)) (cc_37_9 (Nat.sub p 576)) (Nat.blt p 640)) (Nat.blt p 704)) (Bool.rec (Bool.rec (cc_37_8 (Nat.sub p 512)) (cc_37_7 (Nat.sub p 448)) (Nat.blt p 512)) (cc_37_6 (Nat.sub p 384)) (Nat.blt p 448)) (Nat.blt p 576)) (Bool.rec (Bool.rec (Bool.rec (cc_37_5 (Nat.sub p 320)) (cc_37_4 (Nat.sub p 256)) (Nat.blt p 320)) (cc_37_3 (Nat.sub p 192)) (Nat.blt p 256)) (Bool.rec (Bool.rec (cc_37_2 (Nat.sub p 128)) (cc_37_1 (Nat.sub p 64)) (Nat.blt p 128)) (cc_37_0 p) (Nat.blt p 64)) (Nat.blt p 192)) (Nat.blt p 384)
def hc_37_0 : Nat → Nat := unpackHintV5 0xacf06075378cd295be26d06e4939da8669353cc2a590e2dc8dbc8c8ea6623193483226ed6fc3db20584a6621025cde1f749ae3ca448a760168ee574d1dbe3d95b619b5c69395f4cdea91190596fb10f9f7601a40ab9a6d1d66a195aa92c83521661e9dd6cad2fe179a45c34045d35ca878e83103317d9f63a053cb442674b4968e08d1b9acfa84336f460629a888bcad11165727d2a6948a50728c097293791c9a37212b4d03d94984708d538cbe2a716f1516295891448bd3e87e3a680d8248a160a9f421955002fea68036b52401ea9d800007a8000000 0x3d463d18ffe0f1ea7460f4623c7a231f23464233e23c7a233e9cfa7118f467c78008d4629d1f720b905c0ba3119fc2e1701e8d1a3051e2c78b5047bc7a3b9a3468c2de023463cf9f3e3d397468c0044846bfd88e76230783c3e270001e8c07a711a30fa301e7d39f1e2311a30468e468c8fa3467d1a34ffcfa3119f469cf9f3e7cfa33e8c0082e417119f0fa70468c467f0f87c119b466c011e3466ee68cda30b19f3e8c5a3167cf808cd9f3e7cfa3368d1a300211aff6239d88c4e1f1188c3e27000468c11a7469dba30e8c3a30f5c3a7468d3ff4e9c1a34e0d3830e0c3834e9d3a74e0c7b71e0d38781a30e8c1c0d1a3068c1a3077d3834edc1830e1c18707fc183060c1c0cb83819746dd19b466d1b7469c9a3269db83060c183470d3b7470d183060c1a3869dbdcd1b7460c1d0c3870e0db83460db834e0c3830e0c183060e06bc1c0d783060c183068d983069d9a74edcf8f3e9cf8f3e9d19f4e7d1a7479cfc7d1a74f73468d1a33e9d19f3e8d19f469d3a3469ff9f3e7cf9f467d39f4f3b3e5cfc7d397ee7d19f467d39f3e7d39f3e8d39fbe7ff9f3e7cfa34e8cf9bb19f368f1a74f7346dd19b466d1a73e7d3a7469cf9f3e7cfa3368e19f3e7cfa3c69cda34e9d3c7d39f93af46ddba33e9d39f6e8d1b74e7cfa74e7cfa74e6d1b3466d3a711a30461c0e8c3a31183468d1a7fe9c1a7061c1870623468d383d18f11878461d19036e8c00468c47dc0387039fc060321197ee239d85c119b466c11a3462d18b47dc0060d1c3468c1830470d1a3b9a3468c2861c387001589c0e070180c85e423000468c11b31e8f53a353a76ea353a7ce3f38f478f5463e4e8d8fa73e9c78f4ffc78f538f1e3c7a73e3d2e9753aa9d92ec9752e9dbeff4ba5d38f4e9c7a751e4c79355478c793b9a7268d6c6aa7263cf9f3e3c9974e9d5eaf55657b29d1e8f4fa9d5547db51e9c78f1e3c38f0e3c38f0e3cf833e0c78f4ffc78f063c3830e0c7a3063c7a7063c78f1e1e063c38f07034e3c197065c18f1e0c78f060c387061c1ff060c18307031e5fb831f3b063c78b1e3c79b1e2c78f1e2c78b1e3c183060c18f1e3cf83060c18f7e3c7dcc78f1e0c1cfc3870e0c7831e0c7831e0c3830e0c183060e063c1c0c783060c183063c783063c78f1e3db8f1e3d18f1e3c78f1e3c78f1e3c78f1f9c7c3c78f1f731e3c78f3e9cfa71e3d38f1e3c78f1e9ff8f1e3c7972e5cb8f1f3b1e3c7c3c797ee3c78f1e3c78f1e3c78f1e5ff972e5cb8f163c78f1e2c78f1e3c5cfc78b1efc78fb98f1e3c58f163c78f1e3c7931e3c79f1e3c7971e3c78f1e3c7cec78f1f0f1e3fd8f1e3c78f1e3c78f1e3c78f1e3c78f163c78f163c78f47a1c7871e8f0e9f067c1a9c18f1e3d3ff0e0c3834e8d4e9dba8d4e9c3ca30e8d818f1e974ba9d54ea1c3a1dfe8341b25d92e9c79b4e6c7a751e4c7935541831e7cf9f060d51c31e9ee69d3a35a1870e1d5eaf5543a1d0683657b29d5547b351e9ce7cc162c1f8bde2df9bc479d199c9e8dda39e3b462c5ab1bb70c6de1b7c643162f3a3479c2f85f1d97c764f2f8b1bf71188c6e37001d93c764f0582c46371b8dc00debd7adf9bd66dfebde8cd9b468e79b766e7a3768cde7368f3a3ce8f39bc66e19bc66e19b366cd9b379cda3368dd9b9e6dda3be8cddf368efa36e8dba3468d19b6e8cd9b766e79b766e79b366cd9b666d99b466d99b366cd9b466d98f778f47bac7eb77bbf7a31e8c7a3f38f73afc7bb1efd767cfa3478f5c63e18fc6c31e8cf8f4ba5d6fadf5db7d76cf4ba3d2e9757a8d5576cf5db3d1e8f4fabd5519f3e8d1a3467f3a33e7f1a3d67f1a33f8cfbf3efcfef3eed1c33f0d1bb3f0cfe3467cf9f3e7f1a33f0f39fc78cfa33e8cfdf3e7cff73e8cfa33eecfcf3eecfdf3e7ef9f3f7d1db768cfdb767dda3476dddb76ecfcf3eeede39fedd9f3f0d39f3e9c3e5cbb72ffc9970b932e5c468c0b972f9c2e5c9932e133e05c983267c064c993267c99f2605cbe00c2e5fb85c1bb0b85c9970b972fdc2e17099fc099302e5cbeb0006fcb972f8cb970605df972e4c593165cb971e5cb97465c7804c993000185c06170984c2e170984c000b9702e5cbb72ffcb974f972e5d3e7db9b36dd2e5d4f9f3f9d3e6cd9b36972ea7cd83367d067cd9f3697369b2e9f54fa6c1bb4ba0d365fba5d2e9b7fa97367c597366cd9716a5c59716aa0f597165f19f160d4be33e5cf9f565cfaa5cd9b4da6d5506b741a7d66b34da6d554bb352e7cb973e4cb97265cb972edcbff2f9c997265cbb7366db97264cb933e4c1932e4c19b266c993264c99f267c9972e0dd932e4c1972e5fb972e5cb9b2e5cb93265cb972e5cb93265ff972e4c9972e0c98b2efc98b06fcb972f8cb8b2e5cb9b2e2cb97262c98b2e5cb8f2e5cbab2e3cbbb2e4c993260c997260c997265c997264c993265c997264c993265c997262cb97262cb970ba7cbb72ffc2e5d3e7c468c4b9743e7cfe70f87cf8972e87cf833e7c067cf9f3e09c3e07d3e27cff70187cbf70f8376170b85c3e7f02e7c0b9f3fac14b8b2e2d401ef2e7cbe33e7c1817c67cb9f3e8cb9f00b9f3e0022030fb7f61f06ec3e231b87c3e0005ed8173e8cd9b468dbe7fe6dbcdd1c8e36ddba33f17465e3f676e6cd9b371cdc7371b4747cd83367e071b371b475f6f376f55038bc0e2f1bbfd1b368d19b366cda346ddb8f6e3dbb7a468d1a3aa07ad1a32f8d1a30745f1d46cd9b8dc6e6733aa81cde07378dc6eaa99afa66bc6edc33cdd1b7cffd1c8e33e73e172e1f9bb71bb723c38f0e468e0fc3071cf80c3b97c2fb71bf722019dcbf72f837617219fc1bc306fadbeb0eedc5f716dfbd23468d1d003e6dfb97c71c1817c6037870c006e3726e4dc0637f65b06ec6e371b800375e0dd7932e4cbe7b3c5cbe7fe4cbc5cbc5cbb78b932e5e3e5cf933e4c993264e267e8b93064cfc0e2e5ebe5e2e4e2e5eaa07172fde2e0ddc5e277fa264cb8b2e5cb97165cb93164c5972f45cb9757540df972e5f1972e0e8bbfa899327178bc4e2755038bc0e2f1389d55172f45cb974bb9ecf27e2e5cbe7fe7d3e7dba7d3e7e2e5cf9f3e7d2e5d8f9f93e7c19f3e834ba74f974faa7d99069741a5d3eff52e7cfab2e7cf973ea5c7971eb45cf9f574a0f7973e5f19f3e0d4be354b9f3edb6daab320d6e834fa7d3eaaa5d7a973e63c60b160fc5ef16fcde234613d1f3473ce68c58b566306df183b070c1bb21e3062c1e3068c1877bffcbe5f1d9de1c32fbb2197c58dfb88c460301800ec9e3b2782c16231b80c06006f1e3d6fc1eb06ff5efd66cdebcf3c1eb073f5f3ce6cdebcf9c1bb070c1bb070cde3066f183c60f183c60f18306ec1c306ec1c3066ef836f7c1b706dc1b706dc183060c1bb073c1bb073c19b066c1b306cc1b306cc183060c183060cba5d2eeb2faddee3c79f3a5cbacf2fccbcf779f067c1b8c197c6aec1bf06ed7e7c19f06974badf5bebb61aed86974ba0d06db6daaaed9ebb67b6db68341aa8f1f9ecf0f87dced7cf5dcc7ef9f8f7f6fb1e3c60f183c60c783b183c78e9d83860ddd0ebf5faf8faff7abf57e77439dd0e070397cbe1f0faa9dd3e774f81c0ea83e4c99b27fc9930993264c366c0393261c264c99326132604c983264c064c993264c9932600030b80c261326132e170b81326133f813264c9eb26004df93260e193264c01bf264c98b262c993263c993268c98f009972600030980c26130984c261309800132604c993364ff93269b264c9a7cd9b366cda4c9a87366c3a6cd93364d264d4d93066cda0cd93364d2e975541a5d06974ba5d4b9b4dbfcd8b266cd9b262d498b262d54deb262c1c3362cda83866cf93366cf9336a973e6d369b5541a6d069b4da6d2693555266d499b264cd93264c993264c99b27fc987264c987266cd9b364c993264c993064c993064c993264c993264c993264c983764c993064c997ee5cb972e4c993265cb972e4c993264c997fe4c993262c1bf262c9bf264c1c3262c993264cd93d64c593264c593164c9931e4c993564c793264c997264c193264c193264c993264c993264c993264c993264c993264c593264c59326134d93364ff84c9a6cd86cd8932681cf9f0e1f099b1264d0f93067cf80cf933e4c004f89f0185c06170b85c0b9f0f9fc09a7367c1498b262d40fef267c1c33e7cf803867cf93467cf934e0173e7c0044061f67ec3e0dd87c46330984c00099f0269cd9b366c39b0ffc3878d8783c1c387367e266c9c6ece6cd87361cd87361e0e1e8d87066cdc0e371b9bcdeaa071781c5e8d9b8ddfcd9b0e6cd9b0e6cd871e6c7873741cd8747546f587360e19b366e81c3a8db7371b8dc6e3755038dc0e370783d55073741cd86cd8078d87361ff8783c070e7c264c3f1b360736430f0c3c1c3c1f0e0e19f01800dc6e44030b80c2e0de190cfe01e19bd610c38b862c3c3a0e8c3a3a03fcc3c3070e19f0070c06f7e1800cc664cc9980c67ec860dd8cc0e070000ebc03af264c9930f0783930ffc3878993899337130e1c3c7c9930e4c3930e4c3c1c3d130e0c99381c5e2f1389d540e2f0389d132713bf93161c9930e2c9930e2c98b0e4e89f30e4c3ab279ea89bf0e4c1c3264c9d037f5132e4e271389c4eaa071381c4e0f07aaa0e4e8393269343c1e43c4c3930ffcfa6cf9b4fa1c3c4c99f0e7c3a1c9b070f27c3833e7d06974baab320d2e834ba973e9f7f9f3e1d39f3e1d3a871e4c7ad074e1cfd29fde1cf83867cf9f5070d52e7cfb0d86aacc8359a0d3e8743aaa873ea1d390e182c583f17bc5bf3786cd84f37ccdcf399f162cf86e19b2190cdbb370c767c58b367cd9f3617c2f8ecbe3b2f82c3e231187c36003b218ec860b0588c661b0d801b870cfbf37acdbf3fbf59b37acfe79e6f59b9faf9e7366f59fce7cdc336ecdc336ecd9b866cdc33e6cf9b3e6cf9b3eecddf36ecfdf3e6ef9b6f7cf9f3e7cfb73edcd9f867e19b36ecdc336ecdc3366cd9b36ccd9f36ccdb3366cd9b367cdb3269349bac9eb77b0e1e7ce9326b3c9f3273dde7c99f2693864d86bf26ec9bf5d9f267c9a5d2eb7d6faedbebb6fa5d2e9786c326c361aaaed86bb61b0d869349aa8f3e3cf8783c1ee61f3c1ed61f5dcc3ef9f877f6fa1c33e1cf873e1c78783c30f43a187761e1ceebf5f87c7eafd5f9dd7e775f8fc1e5f2f87c3eaa77439dd0e0f07aa7efdfbffefdfbf7efdfbfcf9dfbf7eff3bf7efdfbf7efdfbf86fdfbf7efdfbfcf9efdf7eedff77eedfbf7efdfbf7f7f3dfbf7dfbf7efdfbb7efdfbb7efdfbf7efdfbf7efdfbf7efdfbf7efdfbffefdfef7efdfefcfaf3e77eff7e7cf9f3ebd7af7bf7fbf5c3d70f3e7bfaefdf7eff7df77defbbd7defe7bf7efbfb6fedbf7efdfbf776edbf776edbfb6fedbfb6fedbfb6fedbf7efdfbf7efdfbf7efffbfcefdfbf7eff3ebcefdfbf7efdfbf7efdfc3d7adfbf7eff3e77efdddf7efdfbb7effbdfd77dfbf7efefe7bf7efbf76fdfbf76fdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7fbdfbffefdfbfdf9f3e77eff7e7cf9f3efdefdfefdf0f7c3cf9efdfbefdfefbeefbdf77bfbdfcf7efdf7f6dfdb7efdfbf7eeeddbf6fedbbb76edbfb6fedbfb6fedbfb6fedebd79f3e7ff9f3e7cf9f3e7cf9f3eb7eff5e7cfaf5e7cf9f3eb87ae1dfd77efdfbf9efe7beefbdf77afbdfbf6eddbb76eddbb76eddbb76dddbb76dddbb76eddbb76eddbb79f3e7cf9f3ffcf9f3e7cf9f3f37eff9e7cf9f3e7cfce1f3877efdfbf7f3dfcf7ddf7beef9f7bf7eddbb76eddbb76eddbb76eddbb6eeddbf76edbbb76eddbb76eddbb76edbf7efdfe7cf9f3bf7f9ffbf7efdfbf7efdfbf7efdfbf7f9dfbf7efdfe7cf9f3bf7efe1bf7efefdf7efdfbfbf9efe77eedff77eedfbfbf7dfbf7efdfbf7efdfbf7efdfbb7efdfbb7efdfbf7efdfbf7efdfef7fbf3e7cf9f3e77efdfbfcfff7efcf9f3bf7eff7bf7fbf3e7cf9f7c3df0efdfbefdfefbf9efe7beefbdf77bfbdfbefedbfb6fdfbf7efedbfb6fdddbb6fdddbb6fedbfb6fedbfb70e1c3c6fdfe3cf9f1e7cf9f1e7cf0e1ffc70e1e3c70f1c3c70f1c3bf7efbbef7dde3ef7efdfcf7e1e3bf0e1db876e1bbb76fdc3b6eeddbb70edc3b70edc3b70e1c3870edc3b7af5e7d79f3e7870ffc3870e1c3870e1c3870e1c3870e1bf86fe1c3870e1c3cf0e1c3870efebbf7efdfcf7e1c3870e1bb87de1bb870e1c3870e1c3870e1c3870e1c3870e1bb870e1bb870e1c3870e1c386ff1e37faf5e7cf8f1e7cfaf3e7cf8f1c3870e1ffc70f1c3c70f1c3beef1f7beefbdfd77efdfbf9efc3c77e1c3776edc3776edc3b70edc3b70edc3b70edc3870e1c3b70ede7cf9f3c3870e1c387fe1c3870e1c3870e1c3870dfc37f0e1c3870e1e7870e1c3877efdfbf7f3df870e1c386ee1c3ef0e1bbbf0e1c3870e1c3870e1c3870e1c3870e1c3770e1c3770e1c3870e1bfdeff7e3c70e1c3cf9f3bf7fbf1e7cf9f1e3878e1bf7f0ffbf7f0e1bf7eff1c3c70efdfbefdfefbeefbdf778fbdfcf7e1e3bf0dfdb7f6dfbf7efdfbbb76dfbbb76dfdb7f6dfc37f0dfdb7f6dfbf7eff3e77efdfbf870e1c37efe1ff7efdfbf870e1c37efdfbf7efdfbf7efdfbf7f9dfbf7f0dfdfbefdfbf7f7f3df870e1c37eedfbfeefdfbbbefdfbf7efdfbf7efdfbf7efdfbf7efdfbf76fdfbf76fdfbf7efdfbf7efdfbf7efdfbf7efdfbfcf9dfe77efdfbf7efdfbf7f8e1e386fdfbf7efdfbf7f0ffe3878e1dfbefddbf7efddbfeefdfbf7f7f3df878efc37efdfbf7efdddb7efdfbb7efdffb7efdfbf7efdfbf7efdfbf7efdfbf7fbdfefcf9f3bf7fbe1c3870e1c37efdfbf87fe1c3870e1c3870e1c3870e1c3870f3c386fdfbfbf7efbf7fbefe7bf0e1c3870ddc3ef0ddc386fe1bf86fdfbf7efe1bf86fe1bf86fddc386fddc386fe1bf879f3e7cf9f3e7cf8f1e37eff1c3870f1c3c70f1c3c70e1e787ff1e7870f1e7cf7efdfbf7f3dfcf7ddf7beef1f7878efc3876e1db876e1db876e1db86eeddb86eeddb870e1c3876e1dbcf9f3e7cf9f3e7870e1c3870e1c3870e1c3879e1ff870e1c3870e1c37f0dfc3870f3c3870e1dfbf7efdfcf7f3c3870e1c3770fbc3770e1c3870e1c3870e1c3870e1c3870e1c3770e1c3770e1c3870e1ebd79f5e7cf9f5ebcf9dddf77fddbbbfddddf777dddf777dddfeeeefdf76eddf7d6ffbbfd7dfbe7cf9f3ebefde1ebefdf5c3bf7fbbbb6eedbbb6eedbbb6eedbbb6eedbb76eddbb776edbb776ede7cf9f3e7ceedddfeeeefbbfeeefdf777fbbbbeeefbbbeeefbb76efbf77fddff7efdf3e7cf9fbf7ef0fbf7efde1dfbfddddb776dddb776dddb776dddb776ddbb76eddbbb76ddbbb76dfbf7efdfe7cefdfbf7efdfbf7f9f3bbbeeefbb7eeffbb76fdfbbbeeefbbbeeefbf7efdfbf7eeddbb7efdfbfcefdfbf86fdfbf7efdfdf7eedfbb7eedfbb7eedfbb7eedfbb7eeddbb76eddbf7eeddbf7eff7bfdf9f3e77eff7ef7eff7e7ceeefdf777fbbb76fdfbb7eeffbbbf7dddfeeeeff7777eff7dfdfbefeeeddbbef9f3e7cfbfbf787bfbf7df0dfbf7eeedbbb6edfbb7eeedbbb6eedbbb6eddbb76edddbb6edddbb79f3e7cf9f3e7cf9f3e7ceeefbbbeeefdf777fbbb777f3bbbeeffbbbeeeff7e7dfbf3efdf9bfeeff9f776eddf787cfbf7e70efdfceeedbbb6eedbbb6eedbbb6eedbbb6eddbb76edddbb6edddbb79f3e7cf8e1e3878e1e3878e1e386eeff7777efbbbf7dddfeeeefbbbeee1bbfeeddc387df1f7ef8fbf7c6ffbbfc7dfbe3cf9f3e3eeeddbb870e1bbb6eedbbb6eedbbb6eedbb86ee1bb76eddbb776edbb776ede7cf9f3c3870e1c3870e1c3870e1bbbeeefbbbeeefbbbeeefbb770e1bb86effc3870e1c3870e1bf86fe1c3870e1c3cf0e1bb76ee1df86ee1bb86ee1bb86ee1bb86ee1bb86eddbb76eddc386eddc3879f3e7cf9f3dfbf7efdfcf7efdfb76eddbb76eddbb76eddbb76eddbb76eddb 27 134217727 11 2047
def hc_37_1 : Nat → Nat := unpackHintV5 0xb78a6236938bbacb1cead8791d5adef607532916e94ae34d102b269eed6313780cb66758f54c009d595e543927ca80244cd59470cb1a8c0942112f4a3e1dfcfdc21b34981645a4fe9e855f12982bca9af7774541ce876c29bf2e3835954a16820614ca10c6187dd88aff92055de6418b5c8c096648a92b36326536560ea076ca92fba26a3cd454447065482b0c60f8e58f9e2e9dc3a2c46270ae754d925071a491b732c339e5e68e3cb07d8a9457b7024079503e873106ff5a30c4fb5e15416bc26867f83fd1a786f0a130ae65f60f3ad2411a59a0000469 0xb162c58b91c5cba3fe2cbc5c5917166e05972f272e2eba7165c58b2f234745cb9b2e9e2f0bbfd0b170b8bd5445e22f172f5f2f5172e2c58b165cbd172e5d5d50fcb972facb9728bbf2e4cb972e5c98b162e170b85c2eaa22f1178bc5eaa8b97a2e5cba5d4723947172e5d1ff4626d39b451a38b973e9cfa34b976467e539f367d3a6d56ff52e9d559914e5fba9c76974ba75397554b8f2e3d68ba746ae94de5d397d68d38a5f5a34e5cf9f3e5d3974e9da6a35566459a29d3ea75552ebd4ba700000361700000d86c0f8b167c0dff000366c58b366cd9b3607f0001d8001dc00000d8000000b00d806c03601b00d8000007b01d800000000000001b000d808c58b460006ff9b062c19b066c1802700b808c04601b00fe00000006c0003b80ec00005806c00e01b00d800c000000000000000000000ba5d4e26cd9b44d9bce6cda5cbaa34e9d1a9cd9b366cb9737fcb974d972e5cf9b3e6dbeff52e9d5512e8974ba5d2e9d4e5d552e4cb93553197265f5a726297c69cba74f9cba7364cb9f367cb932e9d3a6d36aa8b3453acd669b4daaa97b6a5d38b162c58b366c597162cb8b066c1972e6ff8b2e0cb9b066c18b0197166c182cb972e9c1972e8c197066cb83160ff83062c583160cb832e0cb83065c19b060c065cbf7065c760cb83060cb97162c58b2e5cb8f2e1cb872e3c1832e5cb9b060c1831f972e5f5972e03065df8b162c18b062c18b062c197065c183060c180cb830197060c183060cb97060cb97160b365f58b2e2c2e2c58b162cb97166cd8b2e8c597165cb97162cb8b366c5972e9cb97165cb9737fcf9b3e6c58b2ffcb97162cb82cb8b0b972e2c5972e5cb972e5cb974e5cb9f2e5cb82c5977e2c58fcb972facb97162c58b2e5cb8f2e5cbab2e3cb932e5cb9f2e4c58b162c58b162cb8ec597160b2e5fd8b162c58b2e2cb8b2e2cb8b2e2cb8b165cb8b165cb974ba6cd9b36972e9b066c1a6c1972e5cdff360cd833626cd9b4539b369b368d360cb974dbfd4b9b554ba5d066d360d1365fba6c7697554b932e4d4d970e6c397360c197366cd8306a432e6cbeb366c52f0cba7369b4daaa6d368341a26d136aaa5cda97368cd9b3e8e371f91c8c8d9b3707d3c5cf9793c6cd9b366cd9f367cd9b466ff9f471b3e8d1d7eff48d3c7e3f5511788bc7d3c9cdd47cf9b1e8c79b3f46c3a30f5463361cbeb461ca2f8cd87367cd9f361d1a74f1b8dc9e3f55133893c6e375546d7d1b4e6cd9b366e372391c6c19b066c19b071b066cda337fcd91b366e0da78b9b2f1b939b066cdc6eff46cdc9e4f5503371b0711b2fde363b8bd46cd8f363cd9ba361cd87a060cd9b366c183a219b365f59b36517866ef9b8dc6e371baa81c0e23711baaa366e8d9b1d65f583f1d8ec7eebd6234625cba4f2fccbcf379acf8972e98cbc32f8c867d19f2f81dc6f8df1d97c765f0b85c2fdcbe5c0044764f1d93c465b0f96c00d63c2d68f383e1f13c763b2f8fde3f1efcdf67d66bd60f1f234718f9c3e78c86000f2f95f2be3b2f8ecbe5f2f8003c1e56cad8ec9e3b278bc5e001b3606cd87d19f218ec7643319b7e3f37bcc66e793cdf30deb378c3e6cf9b3e6cf9b378f18007c3e23118ecbe3b2f87ef86ef800cc3e231996ddbb278ecc73fd86c3600000bfe0002c00046230162c58b0002189c058b162d1a3468c000fe007701d80000b3b80000003b03780ec07e0b00163f007808c026000000000000000000000002ff8b1602c58b00162c458b5462c58b16a705a7160b458b54e2c58b16a73e6cf9b10582dfe0b44582c768b04597d6170b85c2e2a82c58b1162c58b560b16ac162cd82c59f0586c58008822c1160b0582c160020b1058b162c00162c05ff168c58b162c5ab058b058b162c5a7162c58b170c162c162c58b4e6d19b058ec58b0162cbf70582c165ff82c582c585c2e170b8b162c162c58b058b160b163c162d582c593058b0585c580b1602c58002c160b0582c16000b0582c160002ff800b001162d01188c013808b16809c4e07d19f460007f0001677003b80ec000000137802c7e003b01f80ec0be23011809c03e000000001ec076000000000000b16023fe6d182385c6d1a3468e162c5c9c00db73623562c59b8da3a4e6d19b473720d86efe231623564411708b88c3650b560f163c47423468c91a3466cd88d186c366c00160b2209184dc361b00217908c000011ff170b8005802c0460002c58b172347010c4e00007f000580001dc076000002c016047301199c007604f01d817c8600000000000007b01d8000000000b162c58b85c2c5a3fe2c5c2c590b162e058b1727162c58b162c58b17234742c5c3169e1742c5c2eff0b170b175510b2fde163b85c5e2f50b162c58b162c5d0be62c58b562f3d50b7e2c59dc58b1743f164c58b162c58b2e2e170b85c2eaa21710b85c2eaa858ba162c5a2d17239470b162d1ff1629d3ab451a3858b169cf8b458b6467e539f4e7d3a9d4ba755bfd4eaa76644ba25d2e9755458f163d685a746ae953ef169cee9d3a7537a74e2cf9f3e2d3974e9d168b5566455a29d3ea755516bd45a700000160b00001188c058b162c13ff0004e2c58b167cd9f360007f003b80ec000160000000ec08603b02f82c016023011806c8601f3180000007b01d800000000000002d38b1386db9b118b169c13ff369c1383160d383460cda74e9d383162c5834edc1a3468c1b700061b0d83fe5f16276e231180c0600cb8032e03062c262c98dd181d1871b8306374f0c06ddbb70d9b000582c46330180c01b7006dc000633018ccda76e2c59b4e2c59f4e0b1623466d39b469c366c3e2c59f000da704ffcf8b166cf9b3e6c0d9703e5c3e1b0d9ffe27161f4e231187c369d3a70f9f167c4e2d387d189d1e7139b361f3e7c361b3606d381b6e000b0588c661b0d8006c661b1380b0011802c58b160009ff8b062c1a3068c1800b005808c0460370000fe000b0000003b80ec0005802c04600700190c086000ec0c603b021800000000000000000002d168b14e9dba29d38b56ac5a2c5aa34e9d1a9c5a73e2c58b4ffc58b538b162cfa73e9d4ba76fbfd4eaa744ba25d2e974ba5d55164c593554f8c5933ba7269d4c69c5a74f9c5a74e4c59f3e7c5932e9d3a2d16aa8b7453aadb69f53aaa8bb6a2d38b162c58b162c58b162c58b062c18b169ff8b160c59f067c18b018b162c182c58b169c18b168c18b069c583062c583160ff83162c18b160cb832e0c183060c062cbf7062c760c583060c58b162c58b162c58f161c587162c183170c58b167c583060c18b7e2c59dc58b160c18fc597160c583160c583160c583160c183060c062c180c583060c183062c583062c58b058b162c58b058b162c58b162c58b162c5a3162c58b16ac58b162c58b162c58b4e2c58b162c5a7fe7d39f4e2c58b162c597fe2c58ec58b160b165fb8b162c58b165cb972e5cb972e2c58b162c58b163f162c5bf162cee2c58b162c58b162c78b162d58b162c98b862c58b3e2f18b162cb8b162c58b162c762c58b058b17ec58b162c58b162c58b162c58b162c58b162c58b162c5a2d166cd8b458b4583360d4e0c58b169ff9f067c18b14e6dba29d3a751a746a7062c5a97369b7fa9d54e974ba0d0689744baaa2c98b26a9c5874e1c5a7060c59f3e7c18354f0c5a73ba74e9d4865cd9b45a2d5556b341a0d16e8a755516cd45a7467d39f47238fc8e4649d3b783e9e167c5c9e869cfa73e8cf9f3e7d1a34ffcfa3939f468e91a7afdfe4e7e3e9eaa22f1178fc7ea3e7d18f4e3cf9fa461d187aa4f8d1873ba70e9e8c69c39f3e7cfa30e8d3a7adc8e4f1faa89bc49e3f27aaa4ebe91a7466cda3471b91c8e360cd834e0d3839383468d1a7fe6c9b9b6f09d3c2d58b93c9d383468e8d9b8ddfebe9e4fdeaa070388bc45ea4e8c7a71e8fbd230e8c3d03068e1a7860c1d43868e19de1c3ef443366cdc6e372b93d540e0713789bd55335f48d78b45bbc5bb5f8b7ebb77ef16ad58b738b179d678be62e7bbc59f168b16b8c5c3178d867d59f4ba2d6fadf5db7d76df4ba5d2e9745a2d5576cf5db3d56db4fb6d547ab1e8d1e791dcc7dcc7e791bbafa39f3b1fbe7e3dfdbecfcd1a31e3e468eb1a3868f1d0e4723af8faff7abf57e775f9dd7ebf5f97c8e1f0faa9dd3e774f97cbea8f9fcf9cfe73e7ddc3867e1df767f19f7e7df9fde7f1e39e7e7e3e67f1c33f0cf9f3f8cf9f879cfe3867f1e33e9fb9fbe9cfdf3e7cff73e9cfa73eecfdf3eecfdf3e7ef9f3f7dddb776cfdb767dddb776ddbb3f3cfbbb73dd9fb67e1db4e7cfa71fbf11a30468c1b9f03e7c3e8cf800ec1d8231187c3e0b7eeb17e8b45a2d16df7e0003f046370f8dc004458f162c5a3162c7ff1e3e163e170f563c7a3e162c58f7f30b162d5ab163c58b1f0f1f43c7931e7e1f2385c3eff43c7d54c5e61f379b8b462c78b362c7d542c78f1f54eb163c5bf1e3da16fc79b163c78b1e3db8f85c2e170baa987cc3e1f0faaa163e858f0162c0170b162c7ff170b8162c5a0b162c61e2c162c162c58b878f8162c98b3e0b00059fc058b2210597ee0b5d82c6e370162c58b002858b163e81e62c58b7e2c5a02df8b862c58b162c5df16000b0590b21620b17ec16bb0582c160002c580b160b1602c5802c5a2c5882c580b163c5ab058b162c58b164ff8b160b162cf8b162c59f267c980085c4160b3f80b161f0f87c2602c58b1600e3162c5bf162d016fc0167c58b167c58b166c58b167c58b167c580082c5fb05aec160b0582c160b058000b1602c58b262c58b6e2d5ab164c58b262c593fe4c983164c18b064c193064cf932693062c58b26fc1a4c783264d5831e0c58b069c18b064c1ff060c993069c1a7060c18306832e0d064c5b7164c59b164c183064c587261c593060c593264c183060d862c98b7e4c9a0c18b7e4db93062c18b062c18b064c193060c1830683260d064c183060c183164c183164c993262cf8b7e7d162cf9f45b7162c59f3eacf8f3e7cf8f16ad58b3e2c59f162c58b164c98b164ff93162c99f267c99f4f973e9f2e2cf9f167cf9ffe2cf9f3e7cf9f3e4cf9f267cfa2cd8b7e7cdb8c59f16fc59f166c59b169c59f3e7cf8b4e7cf8b4e4cd8b3e4cf8b367cf9f169f3e2d3ebc58b162c58b162c5ab16dc593164c59f167c59b167c59b169c058b0058b058b162c160c58b164ff8b062c193064c182c58b4162c588b1e0b16ac160c98b00059fc058b1188c060310597ee0b5d82c058b162c0016ac587161c58b060c58b164c1830618b162df8b1680b7e2ef8b000582c160b0180c41620b000162c058b1e3c78f1e7c7c3e1f0f878b878f6f0b1ec2c78b9878f3e4cf931e3c78f1e3c9ff1e3e1e3c79f8fc7e1f7fa1e3eaa62f30f8fc4c79f1e3c79f1e3eaa1e1c787aa718f0e2df8f0ed0b7e3c38f1e3cf8f0e3cf8f87c3e1f0faa987cc3e1f0faaa1e3e878f1e3c78f1e3e1f0f87c4c193063c18f070f063c78f27fc78b878f6f0b1e8f858f163dfcc3c783263e4f2787dfe878faa81c0e62f30f1e3c78f363c7d543c38f0f40c18f1e3c983074c31e3c5bf1e3da16fc7df1f0f87c3e1f550381cc3e61f5543c7d0f1e3f7e3f45bf076bf5d8fc468c27a3e68e79cd162d1b9f0c67e19fc643458b4fa33e17c2f8ecbe3b2f8fd17e231187c3e003b1f8ec7e22231b87c6e002dfbf5fbb76bf5dbadf8b7efffa2dfbac5cf75b3c5f3166cd8b458b45e361b8c5c3166cd8b458b4f9b3e6d76df5db7d377d177d5556b74fa6d76bf5dafd168b5555acd369b551e8f55cae67e3dfaadd6af5bcd7ebb5dafe7efcf9f568f1ecacfce33f0cfe361b7d56bf55fb5f6bebb6faedbe9f4fabd56aaccbb5faed7e9f57aa9349b9f3a4c9ae327adc64d7ebb5dafdc64e7b3c9f33e4cf9349bf26fd3e4cf9326fdfa9d4ebf55fa9d4ebb6faedbe9fbe93bebf5faaafd7ebb5faed7e937e937eaa6f7e234608d18376e0fdf88d197c0ee3f77fc1d8fcbe5c2fdc2fdcbe5c2fadbeb0bbfefdcba32fdcbf72e5dfbf0000118dc6e37000b85c7efc468c11a306e7c0f9f0fa33e5f03b8ecde5f77fc2fa311f70ff72f9f37badbebdffc1dbadbeedd9bd469f4fabf7e001bcb608c6e1f1b80088f46ac7a3468dbe7fe8dbcdc7c3e46ddb8f51ef8b8f2e8dfcd9dba36edd1d31e3e9c8d1d1f470d19f9bcad1c8d5d0f1f0fbfc3ea1f32b2fde56bb8bcddbd7dba346dcdb7368d1d54df9a3468d1b7cf54df5a346ef468dbd3adb9b6eddbb7363c78f97c8e1f0faa99bccde5f2faaa5ebe97af0162c0cf3746df3ff1f0b8cf9c5a17165c66edc6edcde2c5ef91a383f0cf90c1600b0162c167f07c43c16bb0b882cbf71bf72fb706fadbeb00291a3468e83bf36fdddfdfb83bfbc36fdfbb7862c58b000582c9b93711bfb2daec6e2f178002f5e0bd790cf80b16017168b2e2234607cf9fce1f3e2c59f3edcfff3e7c3e7cf9f3e2c59f3e7cf9f05802c16bb0b882cbf70162c167f0f9f0fa70f9f0f9f03e7cd9f367c00fe33e6dde7cd9f071807cf9f3e8cf9f3e6cf9f3e7cf9b162c580087dbfb0faec3e0b0588c6e1f0f8001f6607cf936e7c99f6eddbb76e7c9933e7db9ffe7cf836e4c193067c19f067cf9f26b7de0cb932eddf835b836edf3836e0e1b706dd3834edc183264c19307fc1df4e0d3b7060db83860c1a0db97ee0dbaec1976edcf9b6e6cfb7060c1b73e1db873edc1836f0cfb73f0db83060c1b7867dbbbdbb76e0c1b0c993260db836e0c983260db836e0c183060d06dc1a0db83060c18306dd983067d99f3edcf9f2efcfa7cb9f3eef3edcf9f3e7cfe73e7cf9f3eddbb76e7cf9f3e7cf9f3e7cf9f3edcfff3e7cf9f3e7cf9f3e7d767cb9f4f9f2fdcf9f3e7cfa73e7cf9f3e7cfff3e7cf9f3e9cf9f3e7cf9f3e7cf9f36e33e6cfe33e7dde7db9f3e6cf9b3facf9f3e7cf9f3e7cfe73e7cf9b3f0cf9f3e7cfe33e6cf9f3e7d3e7cfa7dbb76eddb9f3e7cfb76eddb9f3e7cf9f3e7cf9f367d99f367cf80b16023461f162cf87c1b73edcfff260c5833e0cf830f9f1685c59714643479c860dbb705802c058b059fcbe8c47dc070c860c4865fb90d761703e6db9b003b9f0e8c39fee0c19f867e1830610e19f86ef870fb830c58b16000b0588c6e030188dc46e000dd981f663cf8f3e7f3d9e1f0f8fc7cfb78f8f62e3cbcd0cf9f3e7cf9f1e3cf9fce7ff9f3f1f3e7cfc7cfc7d3d0f1f0fbfc3ea1f0f5dc5e61e5fbc7cfc7cf9f3e7cf9f3f551fe67c39f0e7f3d51fc67c3bbcf873f4e33e1cf9f3e7cf871e3c7cbe5f0f87d54cde63f1f8fd551f5f47cf8f3e3cfe7b3c3e1f1f067c193063c1c7c1c33f9cfff873786de863d87be2e3cbc37f31f3e0e1c3afa793f7a1e3e1f7f87d43e070e860e6865fbd0d7717ee7cdf7367fbd547c3e70f40c19f867e1830750e19f86ef870fbd30c78f1f2f97c3e1f550381ccde66f554bd7d1f5e6fde0bde2cde3f16ec5bf1d88d184f47cd1cf39a3162d58ddb8636f0dbe321ef162f7a34617c2f8ec7e3b1f82c6e23118dc6e003b278ec9e0b0588c6e371b801bd7adfeb7e6dd9b7f7efbb76ff59bd66f5ebdfff3cf37acdcfd7cf39b37af3bf7fbcde3370cde3370cd9b37acdef36fcd9bce6dbdf766df9b76df5bf7edef9bbe6dbebbffddb776dddb776dcdb7eeeef9b36ecdcf36ecdcf366cd9b36ccdb336ccdb3366cd9b36ccdb31fbc7efcf73cf9e1f9e1f6fe76be7aee63ddcfc7bf9dd9f7ef1e3f7dcf3e7cf58f9c3e78e875fafc3eb757eafcee7f3b9fd7ebf2f97c3e1f56eadcee9f3ba7cbe5f54fcfbf3f9f39f7efcf9fc78f59fc78cfbb3efcfbf3eecfe3c73cfcfc7ccfc33f8e19fc67cf9fde7e19f867f1e33e9cfa73e7cf9f3e9cfa73eecfbf3eecfbf3e7ef9f3f7dddb776cfbf767dddb776dddb76ecfcf3eeede39fedd9f3f0d39f3e9c463c7a31ffc78f078f1e3c1e3c078f878f21e3c78f11a301e3e18f4e0f1e3c78f1e3c78f0020797ee0f9d83c1e3c783c797ee03c783cfe170b80f1e3d1800f7e3c7dcc78f1e13f1e3c78b1e2c78f007931e3c7a31e3c7971e0040f20783c1e0f0783c1e0003c780f1e3d18ffe3c7a8c78f1ea3468c7a31e8f1ea8c7c8d1b1f4e7d1a3c7aa73e9cfa7538f467c7a5d2ea7553b25d92ea5d3aadfe974ba3163cda3363c5aa3de3c58f168dfaaa3d63c5dcd18b46b6b5519b1e7cf9f1e6cba74eaf51aab2bd94e8f47a7d4eaaa3d9a8f4e3c7a71e3c78f1e3c78f463ff8f1e3e1e3c7c3c78f1e3c78f1e3d38f1e3c78f868dba7463c78f1e3c78f1e3c7cec78f1f0f1e5fb972e5cb8f1e3c78f1e3c78f1e3c797fe5cb972e3c78f1e2e7e3c58f7e3c7dcc78b1e3c79b1e2c78f1e3c58f163df8f1e3c78f1e4c78f1e3c78f2e3c7c3c78f878f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e2c78f1e2c78f 27 134217727 11 2047
def hc_37_2 : Nat → Nat := unpackHintV5 0xb02c6395c20872ac2d82d47b215a4bc87541510527b1cf0ce59a149a9943530fe86a5c4cb64a13aec921b41920ba6fa35997bc53caed88d834309d6fb603e9f8bf0aae57c1e3eef4ca6e5d87e2338d247b6f83442d92cbb5aa4502b47d99666005f6c7e88317e662dad6c4c158be434a941079424e06a73ca1a4b7e5f6933678d1de910a1b8c093f6f804762916cdb761b99f52f331e540a604e6f8b48982951aaed28943424b42bcc8e7102903db211ef630a3a5e71c649a048a8441e107c91818df03429710983b0afb054044206f271c06c0e480001b0 0x162c58002c580bfe2c38b162c38b560b160b162c58b262c18b162c182c58b162c9ff162c58b264c993162c582c58b160b162c162c782c5ab058b262c165f162c058bee000b0588c46130982c165c16eef82c058b0162c00160b0582c160b0582c160b0000017fc005808c0162c58b01181c0000fff162c58b00070c2181f267c98026f0058fc00c603f01f810c4602302180000000000000000017c0000000f604300000000000059b162300ffc38700e2c3a30e1c39b462c58b166cd801b0e6cd9b37acd87161c3870e1cd9b0e0cd9b0e0c366c5ab078b1e1b0f06c3a32366cd87366c0d8230588c0e230368c0d9b0d81c8368c375f0d8002c16070381b3606cd81c0e41b20d8000b000003ff0e2c38b001600b00d80010c587161c3870e1c001c30860002c016047301199c00c6043033810c86000000000000000005f00000000003d810c00000000058b162c38b0e2c38b0ffc387162c582c58b162c0e1c38b562c58b0e2c58b27fc587161c3870e1c58b0e0c5930e0c58b162c587162c587161e17cc38b0eac5e70f0b85bf0e2c862c58b0f0fc393162c58b162c58b168c387462c17dc582c587264c387858b2e2c5d7c38b0e2c38b0e2c38b0e1c3870e0b161c162c3870e1c3c1c587838b0e2c38b162c58b0e8c38b0e1c58b0e2c3ff161f36acd8b03870e2c58b167c3ab3eacfff261c5870e1c3873f0c3833eac383167cf8b438f163c3a1e0eac3ab0f1f55ef0eac86ad5ab0e90c3c3562d19f167c58b3e7c387467c3eacf87fb873e7c38751ab4e7d5b7c3a70e2c38b0e2c38b0e1c3870e2b561c3ecc3870e1c3a1d78743ab0e7c3a7370e18b362f59fc5ff17fcfe8cd9bd67f37acdff118b16acdeb8663862c16231181b1b9fcfe7f3f82c6e23118432181b0d9fcfe7f3f82c162319800010e182c583f17bc5bf3186cd84f37ccdcf319f162cf9b870ff9bc643378e19f162cd9f367cd800ecee3b3182c3e231187c36003b31c3f64376ec860b0588c661b0d800b45bbc5afc5bf71b0e18b56ac5b9c58bceb3c5f3173dde2c99f168b862d86bf170c5bf619f267c9a9d16aabb7baeddea753a7d268b45b0d61abb61aed86ab61a4d26aa3d58f461f3c1ee61ee61f3c1ece1e7d8c3ef9f877f6fa1c3461e187861c78783c30f43a187861e1d0e472387d553bbbceee74383cbe470f87d0ea1d3ba1cee870783d567cf9f3c3870e1c3870e1c3870e1f7ef7fbf7efdfbf7cf9fbc3870e1c3870e1c3870e1c3870e1c3870e1c3870e1aa2d45a8b26a2c9ab8dc64c9a38c99327ad264c5ab562c593264f38b268b16a8c993264dc62c993264c58b264c993262c98b164ff8b1693162c593264c9a9d16a4d3a8b26aa893471a9d4e9349a2d16a2c9a8b26aa893449a4d269349aa98f182f78b378fc5c316fc86234613d1f3473ce68c58b5663278f183f270c9bf2193162c9e3268c9800ecee3b3b82cde231198c26003b278ec9e0b0588cb61309803f4da6f5e377e3ce6cdeb5fbf59f8f9e39ee3366cd9b4d9f4de3c67cd9f369b53aaaedeebb71a9d4e9f4da6d36aabb67aed9eb359a6d36aaa9326a4c9a93526a4c993264d36e371b8d264c9e7264c993279cd9b49935c64c99326e3264c993264c993264c993264c99327fc9934993264c993264d49935269d36a7556fa4d26b753a9d26935264d499349a4d55269349a4d269349a4d54de3c64df93864df93864cdeb27af7e79e4f5939faf9e7366f5e7264f7937e4e1937e4e19bc64cde3264c993278c9e326ddd93d64ddb7eedcd9b6f7c9936f7dbdf6e4dbdf264dd939e4dd939e4cd93364c993264d993664c993264d9936622c31bbf188d188b1693d1f3473cc6433e22c5a7f1e33e8cfc300111d9dc76631188c3e1f00111d98e7fb2dbb764f1196c3e43001e6c7ab568cd9b366d5a3366cdabcf9ff9bce3c78f1e3d5a31f2b463e379f38f47931e4c7aad478c793b5ab268c7b631e6cd9b363c79bfe3c79b363c78f1e6d58f1e7cd93367c793566cdaba63c7d38f37bf476e3d5ab1e3d569d5a3d39b8f1cd8f363cd8f1e3c78f97af1f2f5e3c78f1e3d1f6c7a3ed8f363cd8f5e3d78b162c58b23ebd62c870e18bce3d5e7cffc78b163d5a31f2b463e179f38b778b262c9bf16c7718b26738e4c5a631e2e1c7162c5c3fe2c5c3862c58b1ead58f167e1938e7c593177c5df162f7c73bdf23f71ead58f16a7be8b4f0e3c7862c58b162c58b162c5ebc58bd78b1f6c58fb62d176fd8bb6bf176c5af16bc5af16bc7a3d264dc64c9b8d264e58f963d478f55c78c9935b1931e4c98f26a3c98f26a4c9939ea93264c98f1e4ff8f1e931e3c78f264c9931e3c993264c98f26a753aab24d9c6a747a934ea3c9a4d269349aab24d9268f47a8f26a3c9a4d26aa3f78fdf9ecf0fcf0fb7f3b5f3d7731f0e7e3dfd0ec78f193c64c98f1e4ec64f1e3a7e4e1937f43a87dbeaa77779ddcec71397cbe1f0faa9dd3e774f89c4ea95526a935573e755549a4d4993264d49ff555264c99326aaaaaadf5571aaa9355526a93555555daa4d526a93549aaaaaaaaaaaaaaaaaaaa2c58b161c587fe1c38b161c5871e1c3871e3c58b162c78f162c58b0e6c38f1e6ff8b1e1c7870e1c38f1e1c18f361c18b361c78b361c78b1e3c3c1c7871e1e1f0fd61c7837e3c78f0f037e1cd8f166cd8b1e2c58f1e1c38f1e0c7971e0c78f0e6cd870f0f1edc78faf871e1c587161c587161c3870e1c18f1e1c18f1e1c3870e1e0e3c3c1c7871e1c78b162c5870e2c587161ff87161c5870e1c58b162c58b162c58f162c38b0e2c5c3fe2c587161c3870e2c587160e18b167c3831607162c587058b161e0e2c38f0f0b05f30e2c1bf162c58701bf0f0c58b162c58b162c58f0e1c78b062cb8b062c587870c387058bee2c597c38b0e2c38b0e2c38b0e1c5870e2c383162c5fb0e2c1bf162c3870e1c381c587038b0e2c38b1fbf1f8b16fc1f8b7e2df8fc366c279be66e79ccf8b167c370cd90c866e19b86433e2c59b3e6cf9b001d9dc76770587c46230f86c00763ff63f76ec7e0b0588c661b0d800b7efc5bf16fc5bf16fc5bf162df8b173cdeb373c5f3166cd8b3e2c59f170cdc3370c5c3166e19b170cf8b166cf9b3e6c5bb37acdbb17dc59b362cf8b167cfa73e9cd9f3e6c5bb16fc5bb16fc58b162c58b162c5ab16cc59b166c59f169c79f1e7c3c1e0f3f0efe0f6b0faee61dfcfc3bf9fcfdf9f0e7c39f0e3c3c1e187a1d0c3c30f0e872793c3e3f553bbbceee71f83cbe570f87d54ee7f3b9fc1e0f54fdfbf7f9f3bf7efdfc3870e1bf7efdfc3870e1f7efdfbbf7efdff7cf9fbc3870e1bf7efdfbf7efdfbf7efdfbf7efdfbf7efdf8b7e2c5bf162dfbf16fc5bf16fc5bf166f59b16ac58b566e78be62e79bd62f19b378c5bf162cd9bc62e18bc66e1e336acd8b37acd8b7e2c5b736ec5f716ecdebbead5b736def9b162c58b162c58b16ec5bf16ec5bf16ac5b3166c59b16cc5b31f8b16fc1fbf16fc7e2df8fc468c462c5ab27a3e68e79ccc70f1e31f8b16fcc70e1e3c643c68d1c300058fc76771d9dc46233190c00160b1d8fc763f118fc7e3f00163c59b1fac58f168c78b162c58b1e3c58b1ffc78f162c78f170b1e3e1e2c58f1eac78f1e3c58b9f8b163df8f1f6b1e3c58b162c78f162c58b366c58f1e3c78b1e3c79bfe3c78f1e3c78f263cf8f1e2cd9b163e163c5c3db8f162c78f1e3c78f1e3cb8f3e3c79b8f1cd8b162c58b1f5b163c5c2c78ff62c58b162c78b1e2c58f1e2c58f1e2c78b1e2c78b1e2c162c58b162c162c58b162c58b162c58b162c7ff162c7e7170b162c5dcc58b162c58b162c58b162c7e2c58b7e2c59cc58b162c58b162df8b162c78b162c58b162c58b162c58b87fc78f1e3c58b162c9c3162cfe3162c58b162c582c58b05f7162c58b1e3c78f162c597167c58b871e3c3162c58b162cb62c58b058b17ec58b162c58b162c58b162c58b17ec58b16fc58b162c58b162c58b1eac7ab579e57731f3f1efe576b57aee63dfcfc7bf9fcfdfab878d5bf1e3dfd8d5abc758d5c3578e874ae1f3facf5ce77779ddcec74397cae1f0faa9dcfe773f97cbea879b1e6c39b0ffc3871e6c38f0e3c3870e3d1e4c7931e8fce6cd87361cd9b0e3c78f37fc3870e1c79b0e0cd9b0e0cd9b0e6cd9b0e6cd9b0f1be61cd87466f38787c6f58736c3366cd879861c78f366cd9ba63c7d31e1c38f1e9b4e6d1e6c39b361c3c6db9b839b0e6c39b0e3c38f0e1c3870e8f361d1e6c3870e1c3c1cd87839b0e6c39b162c58b0e1c79b0e6c3ff0e2c38f0e1c38b4593164c5a3cd9b161cd87870c38b162e1ff0e1c387167c383867c3831607866f58721c30f07461d1878590f98786c3870c38c30e2c58b366c5df162f78f0e1c78b53df45a70f0e1870e43ef0c0f0c38b0e2c38b0e2c387661c3b30e8b67ec3c35f8b661c3870e1c0ebc381d7875e1d790e182f78b378fc5ef16fcc61b3613cdf3373ce68c58b561b866c864336fcdc31fc3162cdc3368cd97c2f83b3b8ecee0b3788c46430d800ec863b2182c16231986c36006e1c37efcde336ff5ef7e6f59bd7bf3cf37acdcfd7cf39b37af3bf7fbcdc336fcdc336fcd9b866cdc3866df9b866e19b6eecdeb36edbf76f7cd9bbedefb77edefb7bedcdb7866cdbb370cdbb370cd9b366cdb336ccdb336ccd9b366cdb336cc9a4d26e327adc6bf879f3a4c9acf27cc9cf719f267c9937efff937ec326fdf9f267c9a9d4eaabb7baedc6a753a7d26bf5faaaed7ebb5fafd7e9349aa8fde3f787b987cf07cf07b787b587d7730f9e7e1dfd8e870e187861e1871e1e0f0c3d0e861df87873fa87dbebf57e9ddde7773a1c1e5f2f87c3ea1d439dd0e774383c1ea879f1e3c7ff1e3c78f1e3c78f1e3c78f0e3e1e1c7c3c78f1e3c1e3c7eb1e0f03bf1e3ec63c7871e4fc78f1e2c78b1e3c78f1e7c99f263c78f0e3cf8f0e3c78f1e3c793fe3c78f1e3c7a33e8cfa31f0f4e3e1e3c78f1e3c78f1e3c78f07971e0f1e4cf9f263c78f1e3e1e3c7c3c78f1e3c78f1e3c78f078f1e0f1e3c78f1e3c78f1e3c7ff1e3cf9f1e3c79f3e7d58f363c78f1e3cd871f1f0e3e3e2c79b366c78b1e8f163c58f4da1f58f17633e2c38f6c63cd9b366cd9b3e3c79b367cd87367cd8736acdff3e7c79b3e7cf9f366cf9f1e3cf9b8f9f3f1b3e3cf9f1e3d3e7cfa3cf9b3e7cd8f363cd8f1e3c78f8daf1f1b3e3c78f1e3d1ecc7a3cf8f363cd8f3e3cf8f1e7c78f1e3c78f1e3c7ff1e1c7c3c38f878f1e3c78f1e3c78f0e3c5cfc78b0efc78fb18f163c78f363c58f1e3c58f163c78f1e3c78f3f8c7871e3c78f0f0cd93364c78f1e3c78f27fc78f1e3c78f563c7d7c78f1f0f1e9cf9b369c78f1e3c78f1e3c78f1e5c7bb1e3c99f3e4c7c3c78f878f1e3c78f1e3c78f1e3c78f1e2c78f1e2c78f1e3c78f1e3c78f1e3cf9f1e3ff8f1e3cf9f3e8c7a31e3c78f1e7c38f3f733e7c3e71f1f079f3fac783d1e2c78b1e9f03ef1e7ec67cf871e58c79f3e7cf9f3e3c79f3e7cf873e7cf873e8cfff3e7c79f3e7cf9f3e7cf9f1e7c79f3e7e3e7cfc7cf8f3e7c78f0f9f3e0f3e7cf9f3e3d78f463c78f1e3e3e7d7fb1e7e867cf8f1e3c78f07db1e0f3e3cf8f3e3cf8f3f50f3e3cf870e1cf871e1c387a0f41c3d070f41e0f58ec61c3c58c3870fac38785870f6383870e1c3870e1c3870e1c3870e1c3870e1c3870ffc38783870e1e4723a0e9e838787c7eaa20f16383c1e0f07a0e1e838783c1eaa20f10783c1ea8c78c162c1f8bde2df9bc479c399c9e1e1879e430e2c3ab3187c78c2787861f190f187161c3870e1c0076771d9dc1601c466303800ec9e3b2782c16070381c0e003cd8f3f9e370f87c6f5e31fbe7e3dfd8ecf8cd9b366cf8f1e6e367e378f1c6e4f0f8fd54eeef3bb1c7e371b8dc3e1f553ba7cee9f1b8dd5541c7870e1c3873e3cd8f3e1c3d070f41e83d0783c1c3870e1e3763b1d8c387b1870f6383870e1c3870e1c3870e1c3870e1c3870e1c3870ffc38783870e1e8387a0e9e372787c7eaabf0783cde0f07a0e1e838783c1e0f07aa83c1e0f0783c1ea8de3c7adf87d61dfebdfacd9bd61e787861e787861cde70f9f387ce1f387c61e1879e1e19bc61cde30f8c3e30e1c3870eddd87d61ddb7eedcd9b6f7dbdf6f7c3876e1dbdf0e1dd879e1dd879e1cd87361d987661c3870e1c3870e1d987660b1612307c2e318bde3f16fcc767c6433e1f162cfc8cfc7f1e3000587c8876771d98c3e1f000582c8876639fecb6edd93c3e2f001e3c78f0e3c3870e3c387a83c1e0f41e8387a0e1e838787870f0f87d8c3879b1870e1dfc1c3870e1c3870e1c3870e1c3870e1c3870e1c387fe1c3c1c3870f1f8fc3e1f41c7d070f55307987c1e0f0783c1e0f41c3d070f55307983c1e0f543d1e8f758fd6ef71e30e3c38f47e70ee75f87861dfb0cf873e1dc61c7e359e1df87c6bf0e1c38753a9d5576f75dbbd0e8f4fa1d5eaf555db3d76cf43a1d0e87550e1c39f0e1c39f1e3c78fa83c1e0e1e8387a0f41e838787870f0b0e1c3ef0e1e173f87d8e0e1c3870e1c3870e1c3870e1c3870e1c3870e1c3ff0e1e0e1c3878fc7e0f5f0e1e83873f0f87d543e0f0787c1e0f0783d070f41c3c1e0f550783c1e0f0783d50f47b9ecf30f71b8f1eb71bbf1d9f19f867e1a3c7b433f1fc78d4ea755665dbdd76e34fa7d5eaf55665db3d76cf4fabd5479f1e7eaaaa0f507a83d41eaa0e1c3870e1c387a0ffeaa83d555555557eaac741eaa83d41ea0f507aaaaa9dd41ea0f55555555555555555550f1e3cd8ffe3c78f1e3c78f1e3c78f1e1c7c3c38f878f1e3c993264c78f1e0c7931e0c78f1e3c78f1e3c78f27fc783c78fd63c1e0f7e3c7d0c78f1e3c9f8f1e3c58f163c78f1e3c7931e8cd9b463e1fdc7c3c78f1e3c78f1e3c78f264c9931e0f2e3c1e3c78f1e3c7c3c78f878f1e3c78f1e3c78f1e3c78f1e0f1e3c1e3c78f1e3c79b1ffc78f366c78f1e6cd9b1e6c78f1e3c79b0e3e361c7c6c99b264c78f266cd93066cd93063cd93366d59bfe6c58f366cd8f163d37bc78b1e2cdbf1e9b4deb1e2e866c59b1ed0c79f364cd9b366cd9b3e3c79f371bee6e366c7a73e3c99b364c7a6d39b479b1e6c79b1e3c78f1f1b363e366c78f1e3c7931e4c7a3cd8f479b1e6c79b1e3cd8f1e3c78f1e3c79b1ffc78f0f9c7c3c38f1f731e3c78f1e3c78f1e3c98f063c78f1e0e193264c98f1e3c78f1e3c78f1e4ff8f1e3c78b9f8f163df8f1f431e2c78f1e6c78b1e3c78f163c58f7e3c78f1e3c7931e3c7d7c78f1f0f1fdcd9b366c78f1e3c78f1e3c993264c78f1e5c7bb1e3c7c3c78f878f1e3c78f1e3c78f1e3c78f1e3c78f1e2c78f1e2c78f1e3c78f1e3cd9b1e6c7ff1e3c79b366d18f363c78f1e3cf871f230e3e364cd93263c7933f0c9833f0c9831e7c9a33e8cfff360f866f58f07a3c58f163d3e43de3e1d0e1c31e50c79f3e4d1a33e6cda33e3c79f3f1fee7e3fdc7a33e3c99f3e4c789d39f07a71e6c79b1e3c78f1f2f5fec7c3a19f5e3c78f1e3c98f263c1f0c783e18f3e3d390e182c583f17bc5bf3786f39b3393cde7373cc68c58b561b866c8643370cdc321c3162cdc3368cd800ecee3b3b82c1188c861b21843076431d90c160b118cc361b00370e1eb7e6f59b7faf7eb366f5e79e6f19b9f9f3e7379cde7cf9f3e7ce6e19b866e19b866cdc3366e1c3370cdc3370cdb7766f59b76dfbb7366dbdf6f7dbdf6f7db9b6f0cd9b766e19b766e19b866cdc3366d99b666d99b666cd9b366d99b663dde3d1eeb1faddec3879c7e71e8fce3dcebf1f9c7bf719f267c9a3e18f61afc7c31efd863c99f1ea753aaef5dbdd76ef53a3d3e9357abd86b0d5db0d76c347a3d269355000bff0002e0002311817162cb80006c4e05c58b2e8cda33607f0000000000002e0000002c7e01735805c01e017009800000000000000000000005ff801b001162d01188c013808b16806c4e07cd9f3607f0000000000004e00000b1f809ac0011808c03e02700000000f603b000000000000000047fd1c2e004e01700d81ac0162cdc6d1c01b13801fc00000000003b800002c0d602302000d604300000000000f603b000000000 27 134217727 11 2047
def hc_37_3 : Nat → Nat := unpackHintV5 0xac4d3f5527ac4298918cd204a1ba15456b3e8284e717971cd7b96798225ab2ab6b1e49b976c86e1928f692e71b0e78a2a6976c3da2e68511547065e78a068cc63f772b57c015daf4c6679de65653a59ae671aa612e03663db83906b58f2f067ed662cba08758b21843061a055d8d66cb53abc162010eaabc308537340a9eab0792cea0da4b41d247a0390894ebe5068d821f532fd3a838466cab0b8d1eced18dc2c32fac4185b4e814a502339283c3922e64423fbec1c736d820c5143916814422716bd83d6a188573474095931a09f31800c14fa0000305 0x2ff8000b0001ffc02e603f380b162c58003f037819c07e0b00163f0078000430058b162c78f1e3c02600000000000000000000000000000001ec07e0000002ff8b1602c58b00162c58b16af38b162c58b462e162c5c0b162d058b1622c58b166c582f58b058b162c58bd62c58b162e18f368c782c59b167c16000b0580b1602f588c1e2271058dc3602c0582c1602c580b160b160b1620b17ec16bf0582c16002c58b00058b017fc58f170b162e058b162c58ffe2c58b162c58b058b162c162c582c58f162c58b162c5c3058b058b162c78f1e3c162c98b0582cbe2c580b17dc00160b0783c16171d82c6e1b0162c058b000582c162c162c160b17ec162df82c160b0000017fc00580008f38b162c5805cc11e70004de00b1f8013c07e03f03388c00058b162c08600f468c7810c3e00000000000000000000000007b02d8000001ec07e0000002c5800b162c58000b858b163ff8ba1742c7d0b1740b160b398b1626f162c5bf878b058b058b162c58b162c58b170e1e3e058b167c160002c0580b1602fb91089c4160000b0580b1602c590b21620b160b6d82c160b00168b778bcebf16fd9eefde2c7ab168bce2dcebf179c5bf738b3e2dde2c5ae3170c5e3618f567c7a9d16df5beaedeebb77a9d1e9f4fa2d16aabb67aed9e8f47a7d5eaa02c58b16002c58000b858b163ff8b1f42c5d0ba1740b162c58bde2c582c7e0b39c3c582c582c58b162c5c3162c58b170f1f02c593160b000597c58b0162fb80b016440b0b97c1600002c580b160b0590b2160b058b058b7e0b0582c00162c379f3ff1f0b8cf9ff8b0595bb6ec366c162cdc6cdc1be60002c6e4400370d8002c1656cad8732d81b0d8002c58078d87361ff8783c070e2c262c99ce366c039b0861c58b161e8387a087ce1c30070c03c337ac2187162c5878741d1874750f9c3c600002c22018033984300e10fb80786000b059332660339b3218386330381c03af00ebc00162c33dcd1e7cffc7c2e0870e3e708e2c58b1748d1a347467ce2cf9cc587ecfce1c3870c21c708e2c58b170e91a3a000fe3870c21f3000584411fb8770f89c3e2708e10c00160b2b656c17af05ebc8673b65b876cb62f17801f3f9f3e7b67f3e73e7e7c3867e1e3ce7f19f7e7df9fde7f1c3867e1e3ce7f1c33f0cf9f3f8cf9fc70cfc3ce7f1e33e9cfa73e7cf9f3e9cfa73eecfe33eecff73f7cf9fbe7e1db876cfdb867e1db876e1bb3f3cfbbb73e19f3f0d39f3e9c00002ff54009c02e04000b1754009c0000058000405f0039877000000016077020201d81dc0860000000000005b000000000058b09f73479e7ff1f0b89f3c59cc59cecfcc058b91a38e7cf99cc00161117c2f9cc000160b2b65ccb76dd8bc5e003f7e3f162df83f16fc5bf1f88f3a33393d1e7473cce8c58b56063878c86fc58b7f9d1a3ce003b3b8ecee0b1f88c460003b1f8ec7e0b0588c7e3f1f800b7efc5bf16fc5bf16fc5bf162df8b173cde7373c5e7166f39b179d58b16ac5e3370cde3170c59b362df8b166f39b566c5bb37acdbb17dc59b362df8b16defab56dcdb7be6c5bb16fc5bb16fc58b162c58b162c5ab16cc59b166c5b316cc99f267f3e7cf9cf93267cfe327acfe3264df937e4df937e7f193867e193ce7c99f264c9bf26fc99fc64cf93ce4dfbf3e9cfa73e4c99f3e9cfa726ecfe33eec9f7267cf9326fc9bf264c99326fc9bf26ec9bf26ec9bf264c993267c9a7545a8b5163d458f51748e85aba46ae9470b162d1ff55bbd5ab477ab56af5a8d1c2c58b567c58b3eae19f3e2d5a2c5b233f3bcfab3eaddea345aa34ea2d3aab322ad1de9f4fa2d16a2d7a8b56aacc8ab46da7d5eaa6fde0bde2cde3f179c5bf2788f3a33393d1bf473c7e8c58b56063878c87bc58bdf9d1a3ce003b3b8ecee0b3788c460003b278ec9e0b0588cb65b2d800f47aae3730f4debd6efd767d66cd9b368f1ec6cfce3370cde361a6d4eaaccbb7baedd69f4da6d36aaccbb67aed9e9b4daaaa3c7a8f1ea3d47aab574ad5d2ba574ab958f56affab56ad5ab4dbad56ef55ab95ab3e7d5ab3e7d5c33eacfab478f6567e779f367d5a6d53a754e9d4ea755666faad56b74fa7d55ab556bd56ab55664daad36b34fabd54debd6adf9b9e6dfabceacdeb36af7ab9e6df9b9eadfab379cdabcead5ab566f19b866f19b866cd9b37bcdab379cdab36ddd9bd66ddb7eeacd9b577d5ab6f7d5ab6e6dbdf366dd9b9e6dd9b9e6cd9b366d59b666d59b666cd9b366d99b6622c24630b4deefdf67de1f1162d919f8c67f7c3867f7e3218008910ecdfdfb9bddbb3787c3e0022443b37cff65b76ec9e1f17800f47a1e0f21e261c987fe7d5a6cf9b4fa1c3c4c99f0eacf9f0ea1c7ad070f4a7f79f3ea0e19f3e1d59f3e1d5a871e3c7ad07561cfd1f3e7f1aa9f4faab320d3e834fa7d0ea7cfa873eab55aab320d56834fa1d0ea1cfa8756aa3d1eab95c9f8f8f3eaff9f3e7d59f3e7d5a8f1e3c7ad1f567cfd1f569f3ead3e9f3f2b3e7cf9f867cfab3e7cfa8f1eb47cfd2aa7f19f3ea7f7a7d3eaacca7cfa9f3e9f4fa7d3e9f4faad56aacc9f5f9f3ea7cfaff69f55aad3e9f4faaab3eacfab56ad59f56acf9fc6af59fc6acfcf3efcfbf3f9cfbf570cfc356fcfc33f8d59fc67cf9fde7f1ab3f0f39fc78cfa73e9cf9f3e7cfa73e9cfbb3f8cfbb3fdcf9f3e7d5db7eacfab567dfab576dfdb76ecfcf3eeede39fedf9f3f0d39f3e9d56a9556feab555aaac9f3e7cfaad52a7d3eaa9d555555656faabbd5554eaa75555565655daa7d53eaaaaaaaaaaaaaaaaaaa800018c07e04301f80bfe00002c05bf00160000f118008c4602c58b1604ff8006b00370c0fe30162c58b3e4cf9300000000000000000000003d80fc0000000000000162c05ff162c0162d162c458b162c58b00162c058b362cd82c58b162c59b162c58b166c58b37fc58b058b166c58b162c59b162c58b166cd9b366c0043620b0582c058b0166c3e1f0d86c004162fd82d7e0b0582c058b0162c160b0582c0058b162c58b058b00058b017fc162c58b160b168c58b162c5ab058b0162c78b360b162c58b166c58b162c59b162c9ff162c162c59b162c58b364cd930597c58b0162d382c0d80b0b86c160b0588c461b0980b1602c58002c162fd82c5bf0582c160b0582c160000000bfe00ef016fc0001f810c07e063058000231180b162c5808c46007ff8001f162c58b00370c0fe303e6cf9b0000000000000000000003d80fc00000f60430000000058b0162c005e3162c1c602c58b1602c58b7e002c580b166c59b058b162c58b362c58b162cd8b166ff8b160b162cd8b362c58b162cd8b162c58b366cd9b360021b10582c1602c580b361f0f86c360020b160b6d82c160b0162c058b0582c160b00168b778b86bf16fd86e3c62cd9b168b16b3c5f3173dde2cd9b16e3162f1ae316fc5e35f9f367cda6d16aabb7baeddea753a7d368b45aaaed9ebb67aad669b4daa8b1602c580b162f782c58002c5800b7e2c580bc62cf8b162c58b3e0b1602c58f166c162c58b162cd8b162c58b362c593fe2c582c58b362cd8b162c59b266c982cbe2c580b167c0016170d82c160b0f87c36130162c058b000582c582c5bf0582c160b0582c16001b360b1603c59b163c4608ff9b36023371b3648c58b466cd9b366cd9b3e2c58b166cd806cd9bfe6cd86cd9b366c58b366cd9b366cd9b366cd9b360041b21182c46231181b4606cd86c360041b37ec375b0d82c161b0d81b3606cd86c3600000002c1600008ff805cc11e70162c58b0009e043021818c1600b00d810ff8006b162c58b466d19b00370c0fe30000000000000000000003d816c00000000f6043000000d9b058b01e2cd8b1e230366c011e3366c2c67c58b3e06cd9b3606cd9b9e6cf8b162c59b3601b366ff9b361b366cd9b162cd9b366cd9b366cd9b366cd9b360041b21182c3e231181b4606cd86c360041b361bad86c160b0d86c0d9b0366c361b001e6c7a3479e37731f0f8dc3b39b9f431fbe7e3dfdbec78cd9b366f18f1e6ec66d1e3ac66e19bc7438dc8e1f554eeef3bb9d8e371b8dc3e1f553ba7cee9f1b8dd50b162c58b162c58b162c58b162c58b162c58b170b562e162d1ff162c58b160b162c58b0582f18b173f162c58b27e2c58b167c58b164ff8b162c58b162c58b167c99f262c58b362cf8b162c58b162e165c5c2c58b162c59f467d18b05a7160b164cf9f262c58b162e162c5fb162e7e2c58b162c58b162c58b058b160b162c58b162c58b162d59f162c58b163c5a2c78b45a3462c59f3f1f562e3e7c58b162d1ff161f367cd8b0587f19f36ef3e6cf8b1c67cf9f162c59f567ff9f3e2cf9f3e7cf8b167cf9f3e7cf9f3e6cf9f3e6c59f3e2c5a7cf9f459f3e2c59f3e7cf9f3e1f3e7c3e7cf9f3e7c58b162c5a2cfaff62cfafc59f162c58b168c5ab161f562c3e7c59f167c59f167c00000d85c0000361b03e2c59f037fc000d9b162cd9b366cd800017c00c6000006c0000001d802c03601b00d806c03600000005b000000000000021c3058b0c62c598c366c279b373cc67c58b3e6e1ff378c866f1e33e2c59b3e6cf9b002f85f3182c3e231187c36004386ec160b0d86c361b003593166c9ff164c262c9930d9b00e4c9870993162c9813fe4c9804c983264c064c58b264c993264f593264c993262c58b164c9931e4c993464c78000031b80c260b26136e231184c2604cb8132600030980c260b0584c2613098132604c98004c59b166c9ff0993166cd86f59b0f8b167c0e8d18700fff367c098b164c864c19f86033e4cf93367cf93458b162c9b0e1c3268d1a3270c004e09c16dc3edc0637018dc46230f84c13a70269c00160b018cfd90c1c31988c6613098138604e18002f58b00e6cd87361ff87161d581c38b098b261b366c21ff370c2187161c3870e1c861c1c3860337ae1c30e2c58b0f0c3c1d187461e870c00d600b1b81c46031b80c6e3703837ee01e18002c16076607660319fb218386330381c03af00ebc0058b162c3ab0e2c3930ffc387264c58b262cd8b261c387279c98b164ff93261c5930e2c3870e1c38b261c193261c193264c987162c587261e0e4c3ab0f0b89bf0e4c1c3264c98781bf0e2c58baf5c593162c9d70e1eb8b064db93062c987264c38789972707261c587161c587161c3870e1c18b261c18b261c3870e1e0e4c3c1c987261c9933e4cf87561d5870e4c987261ffab3e6d59b3e1c387264c99f567ff9f3e1d5930e4c3870e1c39f861d583867d5c30e0cf9f3e4d0e3c98f0e8783ab0eac3c7d87bc3ab070d5ab861d070c3ab567d39f4e7c9933e7c3874e7c19f6e7c19f6e1cf9f0e1d4e9cfa1d387861d587261c9870e1c38706ad987067d9870e1c38743af0e875e1cf874e43867f17fc5ff3f82c587f37fcdff3f86cd88c58b566f1c3370e18b166e19b466cfe7f3f9fc0016371188c6e1b3f9fcfe7f02180b0588c661b0d801b870cfbf378cdbf3fbf59b367f1cf378cdcfc7cf39b37acfe73e6f1c3378cdc3370e1ff3e6cf9b3e6cf9b3eecde336ecff73e6cda73e7cf9f3e9cfa7367cf9b36ecdc336ecdc3366cd9b36ccd9f36ccdb3366cd9b367cda726eb27ad26fdc64f5afd870f3ebce9326b3c9f3273dde7c99f2693864d86bf270c9bf619f267c9a9d4eabbd76f75dbbd4ea74fa4d86c3555db0d76c361b0d2693551fac787b587cf0783c1e7d8c3e7b387df3f0efedf43870c3c30f0c38f0f07861e87430f0c3c3a1dae87d553bbbceee74383cbe5f0f87d43a873ba1cee870783d513264cf9f3fbc59f166c59b16fcd9b3f8c59b16fcf9f162cd8b362c59b367d59b1e6cf9f1e2cd9b162df9f3e7cf8b7e7c5bf167cf8b162c58b264c58b27fc59f266c99f166c99f162cf933e4cf933e7cd97367cf97166cd8b167cf9f3e7c59f3e2cf8b3e7cf9f3e7c99f3e4c58b367c58b36bc58b162c59b167c59b16cc58b662c59f16ac5b3164c593167c59f367e19f3e6cdb8cd9b3f8cf9b366cd9f3e7cfbf3efcd9b366cf9f366cd9fce6cf9b3e7f39b37acf9f3e7cf9f3e7cfe73e7cd9f3e6cf9b3e6f59ffe7cf9b3e7cd9f3e6cd9f3e6cd9f367cd9f4d9f369f3e7cd9b3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9b3e7cd9b4d9f369bb66cd9b366cfb3367cf9b367d99b367cf9b666d99b366cd9b3e6cfbf75bfd6bf7ec3d70d7ee3c79f5e75fbf77b3f7f3cf3dde7e19f86e33e7f1ae33efcfe35f9f867e1a9d4eabbd76f75dbbd4ea74fa7db6db5b6b6d76cf5db3db6db4fb0d5499326ff5bf0f9f162cdbf162cfbf166cfff166c3e2cd9b468cd8f368f58f0d9b07e8d1e71f9f162cf8004c9813fe1f266c99f0d93162c99f267c981b2e07cb87c0f81f1387c4e0b6e1f6e231187c2606d781b5e001b1986c660b0588c661309801b3f0c58b368b167d0f8b362cd9ffe7cf9f1f9f166cd9f466cf9b3e7c366c3e2c59f0f9f3f9c3e001b3e07ff9f162cd87cd9b3e7c367cd9f3606cf81f3e000b3e1f3e1f0f87c3e1f0f87c3606cf81bb6000b0586c3ecfd87cdc30f88c661b0d801b870cf8f378cd8f3facd9b3f1f39b3763366f1e3ae6cd9b371cf9f8f9cf9f8f8f3cfaf9cd9b366e3e73e7e3bf7e7cf9b366cde3c66f19b866f5c3fe7cd9f367cf9b3e7cd9f3e6cd9f3e6cd9f8de3371f3e6cda73e7cf9f3e9d39f4e9cf9f4e9cf9f4e9cd9f3e6cdc6d79b8daf366cd9b36ccd9f36cd99b66ccd9b66ccd9b66ccd9b366cd9f369c7eb1f9ed79f3c3f3c3ee79e7d0f3c3b38fdf3f1efedf63c78e1db878c78f8763878f1d63870f1e3a1dae87d59eb9ceeef3bb9d8e872f97c3e1f56eadcee9f3ba7cbe5f546e1c3162cdeb162f582c588d19b8da38f19cd9b366f3ff462c5ab8faccf9c59f1f8b7e1f366cd8006e18438e2c59b8e6d19b0f9b371cf86c0deb06fdc0016371188c3e270f89c6e1b036bc0daf000582c46cc66cc3633f65b370c661b0d8013264c5bf16fcfbf162cfbf162c58b56acfc7d5c785ab562cf9fcffc5bf3e7dfbf166e7e7cdbfc62dfcfc58b362cd8b7e2dfbf3e7cf8b162c58b264c58b27fc98b164cf933e4c59f266c99f166cfc7cb9f8f97169cf8b3e2c59f3e9cfa7167d3a73e7c5a7267cf93171f5e2e7ebc58b162c58b162c5ab16fc59b16cc59b16cc593164c59f169cf9f867cf8f7e7d3e3cf9f779f3e7cf9f3eaf39f8f9f3e7ee6ad5ab567cf9f3e7cfe7fe7cf9f3e6dc67cd9fc67cfbbcf9f367cd9f3e7cf9f3efcf9f3e7cf9f3e7cfab3ffcf9f3e7cf9f3e7cf9f3e7cdc33e7cfe33e6cfa7cf9f4f9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e9f3e7d3ebd5d37eacf9f3e7dfab571cf9b3eccf9b3e7cf9f3e7cf9f3e7cdc387fcdc386ec870ff8b362cf82c580b1623366f186cd81b361f162cf86c3e00000b0f88c461b0d800632d80b0588c66006cfb73e5cd9f365cf9f3e6cd9f3f9cd9f367cfb7366db9f3e7cf9b3e7cd9f367cdb73ffcf9b3e6cf9b3e6cf9f366cbe3366cfdf3e6cd9b367cf9f3e7cf9f3e7cf9f3e9cd9f3e7cf9b3e7cfbb3e7cd9b366cfa73e7cf9f3e7cf9f3e7cfa73e7cfa7366cf9f3e7cd9b366cd9b2e6cf9b2e6db9b366cd9b3e6cf9b666d99b366cd9b3e7cd9f4e6cd9f3e6cd9f4e000bfe0002c00046070162c58b00027fc001c302602c58b164c99326000fc086000fc16002c7e00f011804c00000000000000000be000000000000000000002ff8b1602c58b00166c582c58b162c587162c587166c162c58b166ff8b162c58b362c18b162c19b266c982c58b4162c588b162c5ab058b560b166c581b0160b0580b1602cd88c461b09882d382dbe0b000582c058b0162c160b0582c41620b00 27 134217727 11 2047
def hc_37_4 : Nat → Nat := unpackHintV5 0xf1168b774551baec2dbd21154e5e8c871dd45f8829b1bbbe16dc02776bf98235829e9a0bed6ce8e74654f7e31aabf58bf857c56625e1f82ef00e3b97d94b7bd1a6c5c85822dd51b76765d1b1868b57096eaa9cba14ecd86a54289514d5527e92f73b110e99b6f4ca0ab46414bc31901e9867f80c133831f09642ebab286fc384b61a71da00434c416fb5efac42d957a15cebf0a8bd6e4ecb652559831137dd47e4edc393f7a1adf700ca831e59d6db26d984904fc7471045e2c371310038604d9ca00e86120001d0 0x200082c000080e08b1680000c3e083169f067c1800000000000000000000000000006cd8ddbb797fdbb70f079bb7499354697a2e8cbb39dbc78e07839f067c1b76e1b03a5d2e2f17add6e1b36376f2dbb797fc3c1e972dde93265d77a5c0b9741bb78f1c0e073e0cf836edc6e074ba5c5e2f6edd6feedab71e3ff8f3e3c78f3e1e0f03cd88b16a3d1742c78b6478f3e0cf831e7c268f1e3e2f172e3c2e0f87c3c1e0f1e7c78ffe3c78f3e1c7d1f0f9e079b1162d0783e8f8f2078f3e0cf831e7c260f1e3c79fef178b971e1707c7c7af1f43c1e0f00000416010004070170b8000061f0160c58381a38000000001600000000000000000011320e31342064e2209c7f09a3098b164eaaa8183899fa8226444404c193360132613164d262c9a1b36130e4e261c9c4c9932613260013264c193264c993264c9800132e04c984c984cb85c2e132613260004c981326130984c2613098046d4898c1c5819b889373fc59b362d162daa8d9faa81838d9fa9637444cc2c5a2c5a2c162c58b1620b062c5a8b162c5a2c5a2c38b8587170b162c5a2c5aa82c58b066c99b268b45aaa0b1682cba5d2e9749a2d16aa82c5a0b168b45a2d16ab1b8989b109b44e819388a275fc593362c98b164eaaa8183899faaa27445544d2613264c2613498b2693264c9930e4e261c9c6cd9b364c993264c993064c5930993264c993264c993264c9931d93264c264cb972e5cb93264c9972e5cb93264c993264c264c984c993264c993264c993264c993264c993264c982907183a11f819f80883f1fc467c458b6aa3e7eaa060e3e7ea08f911104d264c0260cd9b05260c98b50d9b1264d3e1cfc7c39f8266c4993400f9f260cf933e4c004f89f02e5c0b970b85c0b9f0f9fc9800881f3e07d388c661309801b366cd8783c1e0f1b0d9b0e1c386d362cd8b36c07061c3d1b0e6c39b0e6c3c1c3d506cd87071b8dc7e3f5506cbc1b2f1b83c6e371b8dd541b3706cdc1e0f55fc09ffde2f787161c4e7c7fa037fe1c587161309817f00de2c5efaa03e101c0600073e000010c3f8000010c0d9b08381e0f007066cd81f4f8b3e2cfb41c1870f407361f0e7c3c1c3c007cf8706001f0f9101f2e07cb81f3e1f3f87000f87c880f9f03ebc0e070002fe0100766000cc3f800b16cea8003b3198003300060001310e41070064c000987f0000060c267c0262c59389a3802600004c993261e0f0783c4c264c99b2613498b0e1c3b21c1870f44c3930e4c3930f070f5413261c1c5e2f1389d54132f04c9c4c9c4c3c4e271389d54132704c9c1e0f540824c820e00cf8001f0fe001f3e0003061f3e022c5b233f007c00009a4d0f0798987269f0f9b3e6cf8a1c19316b41c1870f47c39f0e8726c1c3ca87cf8706974baab32172e85cba5d0eab55aab321f3e87d3a1d0eaa00043007f8000b0000162c58b0000600b162c593264c98000000000000000000000000b162c005a2c458b162c162c162c58b162c18b160c162c162c58b264c993058b160b165fb8002c16170b84c260b058002c160b0582c16004cf93264d264d264c99f366cf84c984c9932604c984c1930193264c993264c985c2e05c0984c984cb85c2e1326132613098004c26130984c26001c393162d167dde4c98783c4c3ff0e4cf932746c99b2741336070e7c98b45c1c393064c1a5d2e5cb85c264c9a4d26130980080020b0000203822c5a0000309822c5a4c993260000000000000000000000000001b36070e6c3ff0e6c3c1e0e1d264d4da4e899b26ce7361c38f8586c19b06ddb8dc6e974b9b361b0da6d361b36070e1cd9b0ffc3c1e0e1dde93264d77a4c099340d9b0e1c582c3e0cf836edc6e374ba5e1c3178bd9b359fb86acc000010580400101c03c1e0000181c03870e1e0e1e000000000000000000000000001eac7a3479e47731f3f1efe4767473ede3dfcfc7bf9fcfdfa346fc78f7f234758d1c3478e872391c3e7f553bbbceee752f91c3e1f553b9fcee7f2f97d51fc64e19f864c99f267c9bf26fc9bf26ff3e7273cfe33f3c9f33e4c99f3f8c99f264dfbf264df937e4cf933e4cfa73e9c9bb3f8cfbb27dcf93267cfa73e9c99f3e4c9bf26fc9bb26fc9bb26fc993264c9bf26fc993264c99f269cd6fc5bf7e2dfeb3f9bfe6ff9fc468c362c59b3f9bfe6ff9fc36fc362c59b368cd9fcfe7f3f8002fb86f588c46370d9fcfe7f3f8002c16231986c36003f6d8b7efff8fdfafed88d188b1693d1f3473cde6b3e22c5a633f0cfe3219f467c005f8ef1d9dc766f1188c3e1f00111d9bdffb1fbb763f118fc3e3f00162c5ff162d162c58b458b162c58b162d458b55579c58b5b58b162c58b162c5a8b162c5a8b162e7aa2c58b168b16bac58b162dd63cd9f1e2c58b362cf8b168b45aab22d9d6a747a8b4ea2c5a7d368b45aab22d9168b168b16a2c5a8b168b45aa8b162c58bb5abcf0fcf0bb78b9f3f16fece2f3cfc5bfb7d9f58bd7ac5ef162f7cad5d63e70f9e3a1dae170bb7d54eeef3bb9d42e170b85d5bab73ba7cee9f2f97d50b162ff8b168b162c5a2c58b162c5a2c5a87162c5874d8b162c58b16a2c5aa9bd62c5a83866c99b262c58b162c58b16a2c58b16a2c58bc62cf8b162cf8b16aa2d16aa8345a0d369f4fa6d26a2c59f45b7c58b45a2d55068b41a2d168b45a2d458b5162d5458b17fc58b458b162c58b162c5a8b162c5a8b162d162c58b170c58b162d162d166c58b162c59b4d8b162c5a6c58b162c58b5162d555378c58b537acd9b366d168b555162d459b4da2d169b4fa7d369b45a2d5516bf162d458b17ed168b45a2d168b45a2d5458b162c5c316fc5bf170c5e316fc5bf17bc59b362cf8b167cdcf178c5cf37cc59bd66f18b3f8c58b37bcde3c67cd9f362cd9b167c58b3e6dd8bc62dd9bee7d39f4e6cf9f362c58b162c58b162edbb762e78b762f1cff62d58b662cd8b362cf8b4e8b7faaa2d5458b162d555168b5162c58b55545a2d4f9b3e6d45aaaaaadf5575aaaaaa2d516aaaaabb545aa2d516a8b555555555555555555547ab1ead5dad5e787cfc7bf95cfb5abcf671efe7e3dfcfe7efd5ebd6adf8f1efe579d5dcec6ae1abc743b5cae1f3faa9ddde7773a97cae1f0fa7f4fe773f9dcfe5f2faa378c9c327acdc326fc9bf26fc9bf266c99f3f3c9f3273cfe3ce6cd9f264cf937efcd93d66f193264df937e4cfe3267c99f764fb93767f19f366d39f264cf9f4e7d3933e7c993764df93764df93364cd93264c993664d99326fc9937e4cf934efdfbf7eff3ebcefdfbf7faf5bf7efdfe7cf7f5ebeefdfbf7fdf3e7efdfbf7eefdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e2dfeb16fc7efd18b16acfe6ff9bfe7f11a30d8b166cfe6ff9bfe7f0d86d19b1f8b7e377fdcfe7f3f9fc0046231b86c160b3f9fcfe7f01f8231986c36002dfbffe2dfb6c5bf7ebfb62cd9b168b16b3c5f3173dd62cd9b168b16b8c5c3178d867cd9f369b45aaaedeebb75a9d4e9f4da2d16aabb5faed7eab59a6d36aa2dfbffe3f7ffd7efdd86cd88b1688d181b3622c5a1b3e1f367cd800f71d600231187c3600221bcb608c661b0d8003d462d18ffe0f1eab4603d1828b16a08f3a34616f01e8d1a305162c58b5468d1cf00467c458b4467cf88c79f467cf8f1e7d1a33e7c7c30014628c84642304603c11a301e8c3e1f0011211af11d6c460f0780f4603ed87c5e003d58f468f3c8ee63f3c3ede8dfd9d1cf9f8fcf3f1efed767de8d1ef1e3f7dcd1a3cf58d1c3478e872391c3edf5fabf4eeef3bb9d4be470f87d54ee9f3ba7cbe5f54134d8b364ff84c9a6cd86cd88b1681cf9f0e1f0266c1458b503fbcf9f0070cf93467cf930270cd9f05162c58b53e7cfe33e7c9a33e7c9c300004f89f0187c061f0f87c0f81303e7c099f00110187d987c1c30f88c6613098133e04e18007d3e2cfff03f0cf9f05162c58b51f9f4f9f3e7cfc311a31162d3e8cf9f3e7cf87cf9fce1f03e7c1458b5000fe33e7c0fef3e7d19f3e7c004f89f03e7c0f9f0f87c3e1f0f87c0f81f001103e7c0fdb0f87ed87dfdb0f88cb61f0f803f3efcf9f7f0e19f878df9fc67df9f7e7f7e7ce7dfbf3f8e79fc67e7e3e67f1c33f0cfe33e7cfef3f8f19f879cfe3867d39f4e7cf9f3e7dd9fc67dd9fee7d39f4e7ef9f3f7cfbfb6fed9f7efcfbf767e79f776e7bfb6fedbf3e7e1a73e7d38003fc0100154046230005500f87c0f9f3e7c00000137817c00de08c003e00000008fc04d603b011808c03e01f0000000002d800000000000fdde2dfff1fbf77ef11a31162d27a3473cde1f1162d379f3e6f3e8cf8008ef2f85f3788c461f0f80088fdfbb119ec3e7b00118f166c7ff163c1e2c78f01ffc78f0078f878f21e2c58f1e8c78f1e3c78f162c58b1e3c00d9b01e3cd8f078f162c78f1e3c78f1e3c98f463c780108c81e0b1e0f460f0780f2e03c788c360040f20782c160f0780f1e03c783c1e000f166c59b1ffc1e3c59b3608ff9b4603c58b1e231f234646d1a31e8b162c58f51a346006f59b11ab162cd88cd9b461b1e6d18f1e7cda3367c7c30005a311a3211908c460f0468c07a31186c178230582c846bfd88eb6230783c07a301f6c361b001e3cd8f1e3c78f1e6c78f1e8ea1e8c7ff1e3e1e3e87d0f1f43c7d0f463e1f6b1e3e6d63c78f7f0f1e6cd9b363c78f1e3d18f1e3c78f370f1f43c7a31e7e1f1b91c3c7c3d1d0f1f43d1d54c8e61f238dc3e1f0f87d0f1e3fdc3eb63c7d54c3e61f0f87d50f758fd68f7ecf1f9d7eebd68c7a31e8fce3dcebf1f9c7bf739fd67d1a3c7ae31f0c7e3618f467c7a8d46abbd76f75dbbd468f4fa7d5ea3555dbbe7fb6dbb76cf47a3d3eaf55163c59b163c5a3162cd8b1e2ea162c7ff1e3e163c7d0b1f43e85d0f463c78f1fbc78f85cfe1f6b858b166cd8b1e2c78b1e3cd8f162c7c3c7d0f1e4c7a387c6e1742c7d0f470b1f0f47550f8bc8e1f238dc2e1742c7d0b1f0b85d542e1f0b87c3e1f543cd8f361cd87fe1c3c6c3c1e0e1c38f47131e4e3723366c39b366c39b0e3c3d070f546f59b3740e19b361cd9b361cd9b561c78f1e1cdd07361d1d1b366f1d51b8dc3e47550391c0e371b83d1b4741cdc6e370f87d540e37038dc1e0f41cdd0737543cd8f366cda3fe6cdc6c7c3e366cd9b366cd9b368c78f1e3cd9ba366cda3a366cd8f3f1b1e8e3723366cd9b866cd9b366cd9b1e3cdd1b375551bc66cdd1bd71b8dc3e475546d1d1b371b91c7e371b8dc6e370f87d546eb66cdd1b366fdc6e371b8dc6e37548cd9b3e8cd9b467d5a33e6e19bce6e79b867f19b7e7df9bde7f19b867e19bce6cdeb378cd9f367cd9fc66cf9bce6f1e33e6cda33e7cf9f3e8cfa336ecfe33eecdf7367cf9b366cd9b36acd9f368cdb3376ddbb373cdbb378e7fb366cd9b367cda71e6c7a391dfeaaaa4748ea2f551b366cdab1e3cdd5548e47546eaaa95d55557eaad75551ba91d43ea47555553ba91d46eaaaaaaaaaaaaaaaaaaa 25 33554431 10 1023
def hc_37_5 : Nat → Nat := unpackHintV5 0xd0aa9ce7673bb2a0c4d90193bc544b2618f44efcd3eb7a1116b9a8d85b80552d0aad76065fcac7aee55154a29bbb3d478d94a038e3ce8565e677b2d2c21e7936ea8c75598a29fc2d0cde08809d74be46821e21c06e5f6c66d6f6334838d1940406be5ee959bf5c2ad881d4c22a8a0656b4d88aaa54160d1c8b6089a5284202b41f466ecef62b46df270352475188a820bc5200557e2b288e8c1155bc882d9f439c5ea18b70b0bf71905ce0b62be0a41262e3885b3583b21ee15a9fa09047402a377c0aaa9c000155 0xf8f07a301e3c1e3c793fe3c78f3e7d18fbfc3c78f1e05c1e3c79f3e6cd8f3e3cf8f4fa3c783c1e0022c824607c067c000b8202c3f83cf80000a1f0020e1e0e7cf870580000f3e3cf8783c1e0f07039b0e1c39141c387683a1c3d070e1c3870e1c3c1c3c1c387061c38763f1f87c7e0f5078381c3c070e5dfc1c3c1c3c1e0f0783d54070f01c3c1e0f547c78f1e3c9ff07a301e0f1e3c1e3c98f468c7dfe1e3c793260f2e5c780f366c7f71ef7478f0783c78f3e8cf9ffe234607c3e7e187cf9f467d1c7cfdfc78f3e7c4e5d39f02e7cd9b3ffe366e8fa7d1e3cf9f1b8dc0004581048c0600cf800800b0587f07c3000ee6c0053b9b0020e1e070e18305800000f3e3cfe7b3c3e1f1f067c193063c1c7c19f3f06cd9143c59f68fb9c3d03067d3e7c18393c9e1f1f87d43e070381e2e139797cbe1f0faa81c0e17af85ebea8000860002000000b162c5800ff8001f162c58b3e7cf9f0000000000000000000000003e7db8b3e8b3e82c587cf9f3e23461f162cf8007c19f007fcf8b167cf9f3e7c3e5c3e5c00161f0f87c3e1f0f87c00160b118dc3e1f003e7cf9f1f0f83c1e0fa300e1fa461c3908b16a33e7cf9f067c1a33ffcf9f3e7cf9f87c3c2e1797c8c6e1f3e7cf9f1f0f83c1e3e7cf833e0cfa3467ff88c468e1b704623a470db908b169f3e8d1a3470f8785c2f2f918dc6e6cd9b0059b360b4589b366cd86cd87c58b3e6cd83366c19b366cd8b166cd9b366c162c366c16170165ff82c3e1f0f86cd86cd86c3606c3602c161b0d86c36006cd9b1f0f3746cd9b3ffc3c1e361c39ba361c39ba0d9b1162d366cd9b3e0cd9b061cd9b366ff9f367cd9b87c6c78f366cd9ffe170b9b371b8d86c360000082c00bf80005bc0380b85c000030f80b162c5c8d1c0000000000000000000000000008cf8f47a8d19f3f47d1e78f9f0d9b03e1ba371cd900b0e1f3e8cfff3e7cf9f3e7cf833e0d2e973e7c160b4faf5e7d8fa36e3319b76e7cf86cd80c3870f9f467ff9f467cf9f067c19f3e8f1ecde468dbe7a6f37060e5b781c8d1a74e1305a5d2eddb8cc66af579f6e7c78f479f77a33f47cf9f9bb73e7cfc73746cf9b3f41b361f161c3e7cf9f3e7d19ffe7cf9f067c19f62e9f2fdcf9f0f82d3eaf6edc6633468cf9f0d9b00e1c3e7cfa3467ff9f3e7c19f067cfa3c7b2391a3479e91c8c25a381ba3468c160b5197ee8d8ba36e3319abd46de3ff6eddbb7499363b70db7366c8e8c0e2e8387a3f238e8d19f3f379bb78f4cf833e0dbb74ba5c160f6edd6eb78e4bc6ebd7c76ede3ffcf1d264d6edc371f59b238071641e3a30f4783e478f1cf9f238ddbc7de7e383871cf9f06ddba5d2e0b05b76eddbb1dbfb8ebb6f1c1791d7af0004600b162c58001ffe0b162c59f467d180200b02003800c00f98c0000000000001d800000000000000133e4cfb76eddb9f264cf9f1b9f6e03064cf9fc67f19f3e7c9a0c9835b836e0dbe36e0d3834e0c9833e0d3834e0c9833e0c197060cb836e0db83260c9836e0db83867c1b76e0c183060c1830603e1e6c01e8c78f078b1e8f163d078f0007871f0f1e3c788d183c78f063cf8f063c78f1e3c78f1e0003c380f1e0f1e0f2e0f0785c2e0003c780f1e0f0783c1e0f07800b45a2c162c58b1620b858b5162c58b458b550587170b162c5a2c5a2cf8b062c58b063d19f1e8b45a2d51682c3a0b2e9747a5d2e8b45aaa0b1682c5a2d168b45aa8f4783c78f0783d1e2c7a3c78f1e3c38f87871e0f1e3c78f1e3c78f3e3c18f1e3c1a3468d18f1e3c78f1e3c78f1e3b1e3c783c7872e5cb971e3c78f1e3c78f1e3c78f2e5cb971e0f1e3c1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c518f4600f919b051f0f16a0f4623c7a008c38f8467c478f4f9f460cf9f460c7a33e3c0046a314e8fb8170e05cb81746233f8f0b85c004411a30469c1e0f0f89c000dc6cd806cd86c59b4d8b3686cd8006c39b8fa3467c366cd9b0d9b360cd9b371b366cd9b366cd8001b0e06cb87c3e231186c360006cd81b361b0d86c361b0d8023468d187461d187461d1a3068c1a7069c187061c1a3119b466d188d462d18b468301830e1d1c0c47233e0c183460d183468c1a36e0c383460c183060c0e1c188cb83460d1836e0d3830e0c383060c18311a306235e0c183068c1a3119b4623167d462cfa8cfa33e8c3a38f873e23468d19f468cf9f11c7cfa3067d19f467cf9f3e7d19f467c465cf88c39f467d19f467cf9f4e7d19f467cf9f3e8c469d188d1a3468d19f4e9cfa3468d1a73e7d3a33e7d188d18230e07461d180d1a34627069c187061c1823919b046a3168c5a34003874703068e467c1830011a311f7038703a30180c03870e231da32e002b1381c0e03018234608d7800f47a4c266c9932628f878b5463d18f478f5509871f13264c9a3c7a4c993063c58f8793263d2e9749aa4d09874265d2e8f49a4d2693554264d099347a3d2693551e3c78f0e3c38f0e3c38f3e0cf831e0c7830e0c3831e0f1e3cd8f07a3c58f163d0603061c38f81a3e1e7c183065c197063c7831e3c1870e0c38f060c18306070e1c18f1d8f1e0c7831e0c7831e0c3830e0c183060c1e3c183c783060c18f079b1e3c783c78f1e3c18f478b1e8f1e3c78f0e3e1e1c783c78f1e7d19f463d1f0f1e3c18f1e3c78f1e3c7972e5cb8f078f1e0f0e3c78f1e3c78f1e5cb972e3c78f1e3c1e3c783c78f1e3c78f1e3c78f1e3c78f1e3c78f47a1c7871e8f0e9f067c1a0c7a1c187068c466d19b4628f878b5450e1c7c0c18f8f9f060d2e9751aa9d43a8f41a0d038742e5d46a35543a1d06834468d11a755162c5a2d058b0160b5164c9882d38f161d0ea391c2c19f062c5ff169c58b2e2d2e87162c2e1745a2c160b162c5a2d1e2c3a1d160cf834e2c58bfe0b058b4edc0582d45a76e20b4f23470b165c5a1d0e2c585c2e8b4582c163c78b45a6c99336a6c99336a1b361b361d0e8f1e8e471b066c18f37fc79b1e3d0e972e5c2e174da6c361b1e3c78b166c79b1e2c59b1e1b1e0b45a3c787438f1e3c7c3e360cd831e6c78f1e6ffa1d2e5cb83c2e8f478f0d8f078f66a8f1e3c788f41e3e1e3e1e3c78f478f478f1e3cfa33e8d1e3d1e3c78f478f1e8f1e5fba5d2eaa8f47a5d2e8f47a3d1eaa8f47a3d1eaa000ff00007780b0000203822c5a000030f822c5a3c78f1e0000000000000000000000000007d186cd87cfa33e1c1870f9ffe7d19f067c19f3e8f1ea7d1e0c18f6e3d06c8d1c7d19f3e0703a5d2e330fabd5e3cf8f1e3c79f1ffc3c1e1e7cf8b1e2c58f163cf86cd88b1683c78f3e0c783467c78f1e3c7c7c7c3cba71e3c2e172e5e1f0f1e0b1e1f1ebc0580002c58b160007ff82c58b167d19f4600802c0800e003003e630000005800000003b000000000000000467d19f0e8c3a30e8c39f3e233e8c3e7cf9f060c3a33e7cf9f06dc1878187072346dc1a3068c1a33e0cfb7061c1a3061c19f060cb83065c1a3068c1b7067c187061c1a33e0d1a3060c183060c183089907189a1033f17a2e451fc26174617162cbd555172f03075044c88880197060c02e4c062c1a0c1834468c061c1c0c1838b93265c060c060c18300060c183060c183000060c0183018301830180c0603000060c01830180c06030180c0236a45c60e2c0cfc6e8f945e01d3fd362cd9b168b16d555172f030752c6e889985a2d0603160c1831018b060d458b162d162d061c1c0c1838183060d060d060c18345060c183418b418341aa2d06030680c183868341a0d068341aaa030680c1a0d068341aac6e2626c426d13a067e2f45c8abfc4c597362cb8b165eaa2eaeaa2e5e060eaa89d1155034180cb830180d062c1a4cb932e0c18381870737366db97264cb830183060c183060c183060c183060c183060c760c1830183060c197060c183060c1832e0c183060c183060c18301830603060c183060c183060c183060c183060c183060a41c60e847e067e4747c08a3f87c3e8c458b6aa3e8eaa2e5e060ea08f911109700197060c1418b060d4468c4b9741870703060e01831060d060c18300060c1830001a0c4f83ee00c1803060301803006002200c180306030180c06008cd9b468e372391c0c066c1830603418b060c1b00c3830740c183060c18307030703060c1c540cdc0c1c0c1c0d5d54030700c1c0e070381c0e075500c1c03070381d57f0260dd3bff78bde2c5b70f8ff406e17bffc58b6e2c2e1302fe01bc58b8f54010dc2e00038e000000000000c1bb709188e470032e0c1803418b060c1b40c383074030603060c1c0c1c0c1830600000301910030600c1803006000301910030600c180c060005fc020671c01b80dc2f81fc66002c5b7aa006edc6e000cc00180004c499041c019f0002e00c0b87f098000172e0306017162cbc5d1c0130000265c997974b8bc4e06032e0c18301a0c583060d9061c183a060c183060c18381838183060e2a070381c0eaa01838060e070381c0e0703aa8060e018381c0ea810499041c019f0002e00c0f87f0f8000172e0306022c5b1f47007c0000ba5d572b98ba0c066c18306283160c1ad030e0c1d03060c1a0c1b030703060c1a2a0d3a0c1a0d53ecc80c1a03068341a0d06aacc80c1a03068341aa972e2d168783c5d1ff2e5eb970740cb832f41736172e7cbc1d0e7cf97067c1a1d265cb85c2e974b85c2e5cb8b45a1e0f1f2e5d1ffa67d5835067c19f50d9b0f9f2e5d0e873e7cf833e0d0e972e5c2e1757abc661f 25 33554431 10 1023
def hc_37_6 : Nat → Nat := unpackHintV5 0xb8e84e5b7d3decb1c35614512ac6f0d555538a9a2423416ee99b9947cc9d4be4f2d7123acfa8d831544be80e14fc3f0659098044ba3eb75ade9ab04ef05747490bcb8cf5e5bd3252d73dd7680ee432b7541867bd0bdcd5c59a550abfa36159f178a964e552828c283443538e2309888fa49ec9623ef41d161a5886712741108a1f953ccf539dc763d183876aa1b33420ce5ad061a5622d5edd15844ac9be4104c386e25323a91ac3b47c94343aa8e81b2c8a0b5e8e051d2481dd2c60c8698836fb5012da2800025b 0x161b03e8d18dc01601fc05801cfe000c86dc0008d91b185b40e83e46ebfcac8a958f1e8eaa461eaa09187801a3860e37445540b1606cd87c58b3e00cd81f062c19f067c1803066cd81f458b162cfa7e3e1cf873f001f3e0c181b0d81f161f3e1f0f80c0606cb81f2e000b0588c66030181f3e07d78046cfc46c616d27471f01946ebfc9e88a8f8f1e7eaa479eaa091e78039f3e1e37445540c18033600c183418b0682c580c18381870706cd87c58b3e000c1830600c1803060c183060c18030600c181b0180306034e030180c0600c18030600030180c06030180291b185ab1f818b94f3fe4e44a8f1ed549f3d541278039f3e1e4e44cc2d16a293262c5160b16a2d5ab168b16930e4e261c9c2c993168b162c5a4c993062c58b0993264d2e8b49aa4d09934265d2e9749a4d168b554264d099349a4d269355162c58b162c58b162c58b160c583160c5833e0cf830603062c58b05a2c58b162c170b0e2c38b81a2c167c183062c583162c18b160c58b065c197060c183060b165c18b1d8b160c583160c583160c583160c183060c162c182c583060c18b162c58b162c58b162c58b162c58b162c59f367cd8b162c58b162c59fc58b058b2e5cb972e5cb97162c58b162c58b162c78b162c58b162c59f162cb8b162c58b162c58b162c58b162c58b162c58b162c58b00162c58b00162c58b003e8cfa300058001fc000000160000ec07800007cfe000000000000002c162c58b160b162c58b062c162c5a2c58b162c38b8587170b162c58b162c58b4582c58b062c58b167d39f4e2c58b162c162c582cb8b162c5972e5cb972e5cb8b162c58b058b160b162c58b162c58b162c58b162c58b171b523630b541d033f26e7fc9d48951e3daa9387aa824e1e0067cf838dd11330b45a2cd9b168b168b066c1a0c58b169f067c1a29b362c5160b16a9e4e1d3874f03062c3e7c18352e6d36ff16a7553a5d2e8341a172e85cba2d16aaab59a0d0689d7a274eaa8cfa73e1e0f0783d141c38703a1c5870e1da0e070f41c3870e1c3870f070e1c3c1c387061c387247238fc7eaa038780e5e0f0783c1e0f07aa80e1e038783c1ea919b368d1c6e47238d83360d3834e0e068d1a3a28d9b4627558b562d3b48c461e818346273e0c1c6cdc6d1d7d3c9fbd540e0706cbc272f1b8dcae4f550381c335f0cd7d50007ffe07f01600008c458b40001162d3e8cfa33f87f000000000000000000000000162c0562cf8b0e2c39f05ff3e1f062c18b3e9f458b162d4fa2c183162c5a0d568d1ab0167c161b0b85c160b0582d19f878f8f9f3e8c3c1e3e0cf833e8cf9ffe2b5627d162d58b53e8ba16ac5b27cf9f467cfc6e36170bcae3e371ba74602c581c387c58b3e023fe9c3e0cf83469d38b169e6f23468d1d1f9183068d1a381c08d5a3461b0d85c2e23198bc5e9d18b4e2d3a3468e469e8058b468d19ba0e8c383a0d870f8b167c004e23fe7c19f06170ba34e8d186c36271788c6627560f4e2c58b163c7d271e8e47875162d47a3e898f26c8b162c7ff169c58b1e0cf831e3c2e172e3d2e8f0783d1e8f162c58b43875162d162d38b163ff8f067c189d583d3c3e1e3d3a3a1f0f51e9d1ca2c58f1e5c7a5d1e170ba3d1e0f07802ff802c468c00003e1f3e022c5a3d19f1e00033e00b168cf8007f01381f0059dc0000000058b00582ffa3162d5a7d160c18b162c59f058b1162d1e8cf8f166cf83162c1c30162cd9f0161f160b2e9c58b165ff8b16170b972e0b0582c162c588ff9b0d9b3e2c59b0039b3623958b16ae0e1e8dc6d1a3367cfc0e0d86d18b166d19b360d19b367c181b368d585c2e1b0da3361b0d86c366cd808ff80b0586c086002c58b17070f00470e1f3e010c0162d1a30070c3e7c0005809c0f8000007b0760000b3ffc58b058b058b3e2d0e2e458b162d3fbe0e1e85c2cf8b3e7e170b162c5a33e2c583862cf9f062c58b162c582cba7161f16974b972e0b05a2d162c587f0fe08c0162c58b3f807ffe0b162c59f467d180002c00460dc3f807ffe0002c000003b8000000000000000b162c58b162c58b162c583062c58b458b169f3e7cf8b018b060b162c583162cf83167c583162c18b160c58b062c5832e0cb832e0cb83062cbf7062c18b062c18b062c18b062c18b062c18b060c583062c183060c0000fe2002a80230015400f9f3e7c00000000000000000000000000000000003e7cf9f00000000000005555410000000000011505c3e55167cf8b55878f955145555547aaaaab2aaaaaaaaaaaaaaaaaa2e1f2aa23d51551510eac2cf9f16ab0f1f23d5506aaaaaaa8a8aaaaaaaaa8a8aaaaa0a042c55045a82a802a1d58162c55878f916aa83000411105051100111105051100045a80282a8002c588755655058b116aa8355364cd930005051111110005051111110045416ad58b55160c98355260c983554515555526aaaaaaa8355555555555555545ab562d54583260d54983260d126a8aa8aa8756445aa0d5555555551515555555551515551505ab562d545933e2d54f933e4d5514555554daaaaaa9d4faaaaaaaaaaaaaaaaaa26d1155555590ea2d5ab16aa8834fa8b267c5aa9f267c9a2a2aaaaaaaaaa2a2aaaaaaaaaa82802c58aa03162a93064c1822d41540150eaca8b541800a2888882a23b500111111050500550f0795511ea8aa8aa87560e1c38755838790eaa83555555454555555555454555551e3c78f1e4ff83d180f079f1e0f1e4c7d05c1e3cd9f1e8b459f1e7c783c1e8a83e1f2a93064c1aac0c7caa8a2aaaaa3d5555595506aaaaaaaaaaaaaaaa8f87caa4c19306ab031f223d51551550eaca8b541aaaaaaaaaa2a2aaaaaaaaa2a2aa8f1e3c7c3e1e1e0f13064c18f1e3c9ff07a301e0fa3e3db908b168f1e4c79f3f1f8f8f1e1707c3e1e0f078000020b00800203830b4000061f0458b6467e00000000058000000000000000000b161b36070187162c593fe4c593064c19f268b16c4d1c934983067c9ab41a2c593267cf87c3e974984c2693498b1ffc78b563d162d162c366c1f01e0e1e94793263d61f0b163c19f062c58f1e97478dc6eddba3d1e0f078f1e2c58b1ffc58b458b478b058b05807838784164c98b50582c58b160c98b3e7c18b162c5a2cba716a2c6e376edc58b458bf62d4582c162c58200022c5a004c458b4993264c0100581001c0060130000005800000003b0000000000000001e8c7a3472387c3e4623368c3a322878b46c235187a468d1a3563c7ab91a3919f460d19f460e472387c8e1f50f81e2e119791c8e472387c3eaa11a3846be5f2faafe07ff8316370ee078e1dbc70e0ff8bde0c3f8dc58b1bc76e1f21c7b6005fc0002a80582c86edc63878e1c00161fc800582c05800bee0000016c0162c09ba36e0f85c0dd6e6c00058bbed235187a1bb7378b17be468e3e0cf8305802c058b059fdb83e21e0b058b06fdcbbf1bf72fb7000582c9b93705ebc17af178bc0000bf80b0590000b0fe402c005b70002a801bb71b80cdbc7660b000400000918cc2e2e847e067e8582e3fd145e18fc1b3605547d1d54b1f472873e7c3c2c88880da6cd800b160002c59b4366c361cdc6c39b8f8b167c366cd9b0d9b360cd9b369b162cd9b366cd82c0160b058b0366cbbf0587c3e1f0d9b0d9b000366c0d9b0582c361b0d86c007a39b91f185b40e819f2570faff50c50f6f23366d1d554dc3d54b370f2836f0c1c3e88aa899f267dbb76edcf93267cf9f067cf83260c9833e0cf836e37367cd9f0180c193167d6f370edc3b78187d3e7c183069c1a7064c19f069c1a7060c1830613160c4e5c1b706dc193064c1b706dc183060c18dd7831baf060c1831e7e6e3e26e30b6a3e033f49e1f5fea87c3143cfc8cd9b3f547cfd5552c7e50e7cf8787d11551f067c3e6cf87c59f4f8b3e1f3e7cf9f0e7e3e1cfcddbb76e7cf9f3e7c3e9f3e7c19f3e7cf9f3e7cf9f3e7cf9f0f973e1f167cf9f3e7cf9f3e7cf9f3e7d39f3e7cf9f3e7c3e7cf87d7b76eddb9f3e7cfb76eddb9f3e7cf9f3e7cf8042c918c2d00740cfd0b05c7fa86287c38366c0aa9187aa96461e5070e183858111100b16023461f162cf87c1b73edcfff0983160cf833e0c0fadcd8000b167d9187461e060cfa7cf83060b00582c582cf97d188fb80e190c180b162c863b4e5c00160b118dc060306ebc1baf00 25 33554431 10 1023
def hc_37_7 : Nat → Nat := unpackHintV5 0xce8f6364a0a9f1b127d823ad4bdacdc5dc843ad8ad67669171ad8b6fd67a12ea882d54fe517a560a4d12b616801a513542b397aebcc924ace32f58d0e1ad88388e13f08af1ef8a2ef38d0e75571c399f431b6bd90d5c167657b59b032a2d6bd570aa36ed522abc2636b7d262ae28c29bb43c49420c746cfc9a6879c5223aa0909c4b414d83a88670d4432f62418a435cbc3a3a591d402a7e84142d44897c26a47f8fa21cc8c0fc947475aa2834f17917a2b58a6d5904882ba1c61f80bd098040578c0fec100001fd 0x2c58b162c1e1c78f160f4583162c7a2c58f1e2c58f162c78f0e3e161c582cd9b163c58b1e3d1f0f1e3c18f1e3c78b366c58f162c78f078f1e0f2e3c78f1e6d1a3362c58b162c58b162c1e3c583c78b1e2c78b1e2c78b1e2c78b162c58b162c58b161ff8b161c58b162c58b162c58b162c78b162c58b162c58b1e3c78f162c58b3e2c58b162c58b162c78f1e3c58b2e2c58b36de39b162c58b162c58b162c58b162c58b162c58b162c58b162c58b00162c58b0000ffc00059fc0001f80f058b162c0078f1e3c000fff0000000000000000000000000058b162c582c58b162c160b062c58b458b162c58b162c587170b0e2e162c58b162c58b168b058b160c78f1e3c58b162c58b162c582c58b05971e3c78f871e3c3162c58b162c58b162c762c58b058b173c58b162c58b162c58b162c582c58b05a2d162c58b162c58b170b1722c5a2c58b16aa8b062d41ff1e3c78f45a2d05a0b5547a3d3e9f45a2d162d162d55168b45a2d54000010580400101c05c2e0000187c058b162e468e000000000000000000000000001e6c79b0e3c38f0e3c38f361b361c3870da3e1e2cda3c0e870e3e361cd87361c7870e1c3871f07066cd87066cd9b368c78f463c3871e6c365cd86cb87366c387361cd871e1c7870e1c3870d9b0e1b361c3870e1cd87361c58b0ffc0e2c1602e0e1e0e1c58b162c78b361c3b0c58b17fc0e07161e1871b8dc5df162c582c161c58b161e18b162c58b0e3cd87362c38b0e3c381d366c59bd160b17bd1f0743871f0b0e6c3c3861c58b170ff870e1c3871607070cf87062cd9b177c58bde3c3871f7c2f7c2e1e1c30e1c587161c587161c3b30e1d98717af0e2f5e1c3870e1d7875ffff89c162db88dc0e5c38b161ff870e2c58b163c5b3162c5ff161d987058b05b3878f8160b0ecc5b30382c58bbe2c6e33162c3874160b00100041600004070458b4009800309822c5a4c99326000000000000000000000000001b36070e2c3ff0e2c3c1e0e1d162d47a3e898f26c8b162c3ff161c58b1e0cd831b8dd2e8f0783d1e8f058b03870e2c587fe1e0f070e8b458b164d45a2c098b2680f162c3ff161c58b160cf831b8dd2e8b0582c58b458bf62d458000020b002fe00014300e01e0f00000c0e01c3870f070f0000000000000000000000000000703c1c387078f1e3c38b0e870e1d0e1c3870e0783870f070e1c3870e1c3870e1c1870e1c0e1c3870e1c3873e8cfa30e070e1c0e3c78f1e3c3870e1c3870e1c3870e1c381c38703870e1c3870e1c3870e1c3870e1c387363c78f1e6fffffffcfffc7fffe6ffff3fff078f1162d1e3fffffffc793fe3c78f37ffffffe7cd85c1fffffffe0f078b162c587038b0e1c381c0f070e1d0e1c3870e1c3870e8783870f070e1c3870e1c3870e1c1870e1d0e1c387162c58b162c58b0e070e1c0e5c3870e1c3870e1c3870e1c3870e1c381c38703870e1c3870e1c3870e1c3870e87038f0e0703a1c587478f1e3c3870f070e1e0e1c3870e1c3870e1c3830e1c3830e1c3870e1c3870e1c3870e1c381c78703873e6cda71e3c78f0e1c3870e1c3870e070e1c0e1c3870e1c3870e1c3870e1c3870e1c3870e1c78f1e3c7a71e3c78f1e3c78f1e2c78f1e6c78b1e3c78b1e2c78f1e3c79b266c98f1e3c78f1e4ff8f1e3c78f1e9cf9b369c78f1e3c78f1e3c78f1e5c7a71e3c99f3e4c78f1e3c78f1e3c78f1e3c78b1e3c78b1e3c78f1e3c78f1e3c79b1e7c78ffffffff1e7c78b163cfffc7fffe6ffff3fff079f078f1e3fffffffc793fe3c78f363c78f3e9fffffffc2e0ffffffff3e3c1e0f1e7c79f0e0783870e0743c1c38743870e1c3870e1c381e0e1c3c1c3870e1c3870e1c387061c38703870e1c3873e7cf9f3e3c79f0e070e1c0e5c3870e1c3870e1c3870e1c3870e1c381c38703870e1c3870e1c3870e1c387000004160100040700f0780038003038070e1c3c1c3c0000000000000000000000000000200082c000080e08b0e80000c3e08716870e1c3800000000000000000000000000f1e3c78783c1e0f070f0f0e1e161c3c2c38787c1c3870e1c3870e1c3870e1ff870f070e1c39f3e7cfd0f1f0f0e1c3d0f0e1c38787870e1c3c1e0f0783d541e0f0783c1e0f078380080020b00800203830b400f80030f822c5b233f000000000000000000000000000f07c3cd8f078f363c78f1e2c7a3c58f478f1e3c783e1e1c7c3c78f1e4c993263c1e0c7931e0c78f1e3c78f1e3d19b368c783cb8f078f1e3c78f1e3c78f1e4c993263c78f1e3c1e3c783c78f1e3c78f1e3c78f1e3c78f1e3c78f363c7ff1e3c79b0f078983260c78f1e4ff83cd88b1683c1f47c7903c7931e3cfc7e3e1707c7c7af1f43c1e0f162c58b160b162c58b0582e162c5a2c58b162c58b162d170b0e2e162c58b162c58b168b062c58b063c99b1e2c58b162c58b162c162c582cb8f4e7c793366c98b162c58b162c58b058b160b162c58b162c58b162c58b164c993263c78f1e3c78f1e3c987fe3c7871e3c78f1e3c78f1e3c7931e3c78f1e6c78f1e2c78b1e3c78f264c993366cd9b1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c7a3c1e3c783c1e8f163d1e3c78f1e1c7c3c38f878f1e3c78f1e3c7931e0c78b1e0c993264c78f1e3c78f1e3c783c78f0797366cd9b1e3c78f1e3c78f264c9931e0f1e3c1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c79b1e3c78f1e3c78f264c9931e3c78f1e3c78f1e3c9ff1e2c78f1e6c78b1e3c78f163c58f7e3c78f1e3c7931e6cd9b363c78f1e3c78f1e4c993263c78f2e3fb8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c58f1e3c58f1e3c78f1e3cd9b1ffc1e6c458b478f366cd8f1f03c1e7c7a31e13099f267c99f467cfff3e7c2e173e7cf9f178bc79f5e7c7c33e3cd9b1e6cf8f07c6cda30da3e1e2cfa8c79b1e3c78f1e7c1f230e3e364cd93263c7933e13067cf93063cf93467d19ffe3cf9b368cf8f1e7cf89cb9f13971e8cf8f267cf931e6c79b1e3c78f1e2f5e3c5ebc78f1e3c7931e4c79f1e9c79b363ff8f1e6cd9f1e8c79f267c99f467cfff11a31162d0f87c7af3ebc1e1f3e7d19f3e7cf9f3e1f0f8f1f0bc5ea8f1e3c788f41e3e1e3e1e3c78f478f478f063c783264c993478f478f1e3d1e3c7a3c7a74da6d551e8f49a4d47a8f47a3d551e8f47a3d54001fe0000c301600004070458b400006130458b478f1e3c00000000000000000000000000000000001760008001c00954002e0003553e6cf9b00000000000002e0000000000000000000000002c011d8022c5a0700200458b43e00033e6cf9b00000000000004e000000000000000000002385c000000b0100381000b166e368e0f8000c000000000003b8000000000000000000005e170000002c0400e04005c58b2f234705c00060000000000005c000000000000000000062e8000002c0400e0400972ec8cfc1f00018000000000000000000000000000000002c004000e0047c58b3e00003000183060c183060c18000000043000000600000000000000000001f162cf8001b062c19b066c18000002c0400e04017001800000001b000001d80000000000000006ffa5d0fffc361b66a91b185ab1f8197a7fa9c893ca8f1ed541172f0541cf9f0f272266000000005808024c9a070020049934260003264c9930000000000026000000000000000000017162cb8017062c19b066c18000002c0400e040170018000000017000001d8000000000000000017162cb8017162cb801f367cd800000001700058000003c0b8000000000000000ba1646c616d47d067eaff0ba28bc117a8b8b165eaa2eae822e5e0a83973e1e164554000000020b0000203817162cb80000c2e05c58b2e7cd9f360000000000005c0000000000000008da91b185aa0e819ba7fa6d488dca8f1ed546c3d045c3c1503366c1c6e8899800012e5d0041974d83360c0000016020070200b800c00000000000000000000000000000003c1e000000580801c08003870e1e0e1e038000c000000000003800000000000000000008e47001b066c1c0cdc000000b0100381005c006000000000000000000000000006cd8fa1e6cd8783c6c19b066cd9f37fc366c458b43617a2e6cb907cd9b366cd9f3f1f8f9b361b2e5cd8178dc6c361b0d9b079b1e6c7c3e0ea2d1e8b163c9a8f478131e4d01e3c78ffe3cd8f1e3c19f06170b971e974583c1e3c7a3d1e3cd8750e8b168f1e6c78f1ffc783360c366c1e6e1f0f1e6d1c0f07a8f3620f1e5c7a5d16170b8f1e8f4783c1e5cfff2e5c2e6c2e5cf971721d162d8387a02e6cd9708bc8cf97067c1972e170ba2d165cb85c2e5d8ba7cbaf0458028b160002c5a82c588b168b0e2e161c5c0b1622c5a2cf8b062c58b067cd9f3602c1602d1160b058b0162cbbf0b85c2e1700110162c058b0582c160b0050458002a8282b21d4162c55541a2d4162c553e6cf9b11da82a02c4145111105050011111100058b023608e17051b0e08d162c58b4680230f41b362b162cdc6d1c8cf9b068cf9b0606c3608c588d59101b0e08cb88c36000b05910234608d786c36002c58b162e170b470b17450b162c168b162c38b24582c3d0b162c58b162c5c8d1c2c58b062cf8b070b85c2e175502cbc0b17178bc2e170b85d540b1702c5c2e17542d168b91ca3858b168ffa8a9cd8b14582c5ad0b1187a169cf8b458b6467e3e7d3833e7d3834ba7558b53aa9d990b9742e5d2e9745a2d559913ab44e9d3ea755 25 33554431 10 1023
def hc_37_8 : Nat → Nat := unpackHintV5 0xcec709e5ef5d31eac3589d560c0df035ffd1caf21b757241b3b75e70d99586ac6b17f5ea12eabbae5d48b54a8e2d8d43d8cf9c7d5c4d7432a5b3c1b293919908f03c62488e1e64b10a353f80d511bf26511e32d82e61adf701cbc3682631ab8224d1052f649cf9b046821782a82b449f357a2a0a925ab133cd5894715d4720c620ddacd04a0927ddd1d3c92971d134d8ddf2aa6426b530187e97b3164b212e253cd4f26d4c4925c43890d08446f45d1dd36a0c8698c4e058c2225370ef68704b1b280dede80001bd 0x166c59b00983366c0da2c18b167d0d9b0f8b167d1879187a70133604c58b26007cf93067c99f26000b6e1f6e09cb8272e231187c26000b058335e0cd788c6613098013262d58b568d1a391c7a0162d1a3466e83a30f1e8361c0e2c59f000984ff9f460cda33e7c185c2e23118bc5e2319813064cd802cd8b260b164d162c9a1b36130e4e261c9c4c58b2604c980013264c193162c993264c9800132e04c982c984cf87c3e1309800132604c982c16130984c26007d18b45a7d1a38f9fa03e7cfa3466e839f0e4e8361c362c39b000f87ff9f3e7c19f061f0f807c3e1f1788c666cd8f0e6c79b366cd9f8e7cf9f0e7e8f87cf0b266c5a7d162dfa8745d1fcf9d9366cf9f567ff9f3e7c39f0e7cf8b267c99f3f1f8f9f3e9f4fb33f2f8fb366b35987363f38f8f9f367d59f167ff9f4e3cd8f1ffc78f1e6c79b1e3c38fa3e1f3c0f3622c5a0707d1f1f9c81e3cf9f3e1cf871e7c260f1e7e3f1f3e3c2e0f8f8f5e3e878f1e0f078b1607160b362c58b57fc5ab0f07858b45a2c58b7ea1d161bc5a06c5c3171c581c0e2c99f162db8dc6ea7458b160b058b168b17ec5a8b038007162c3801ff8783c01c362c16070d81c000038700000000000e007061cd802c581c387438b0e81cd870e070e1e0e1c3c1c3870e01c3800070e1c1870e1c3870e1c3800072e01c382c6e070381c0e0001c38070e070381c381c381c0e00cc162c58b47238047fd9802c161b0066006d98000000006c993162c5ab3e7e3870efcd8b366cf9b166cd9f7e7cf8b162c98b27fcf9f4fa7cf9f4fafd9b316bf45ab562d0f1d587458b362cd8b7fbdfaa2c99f168b3e9f267c98b3e4c99f16a745aaa9d4ea74e8b4e9f49a2d16aaab5fa2d9a2d9a4d26aa4c98b1700cd82cf8b3e1cd8b36acf9f8e1cf873e7cf8b162c98b27fc067c19f3e7cf87c3e2cf8b7e33198b09837e6c582c58b162c39f458b3e8b56ac5ab0f1e3e1cfa7cf8b167cf8b267c58b05c7cf93064c58b267c99f262d39f167c4e5cf89cb9f162cf9f4e7d3933e7c98b162c58b1faf163f5e2c58b162d58b7e2c98b262cf8b4e4c26130162c58b0582c588e472303e1c00987f019f0000000000f87c19f367c3e7cf9f3e2cfa7c59f55ab56acf873f1f0e7e3e7cf9f3e7cf9f3e1f4f9f3e0cf9f3e7cf9f3e7cf9f3e7cf87cb9f0f973e7cf9f3e7cf9f3e7cf9f56ad5ab3e1f3e7c3eacf9f3e7d5ab56acf9f3e7cf9f3e7cf87c0168b4580b16238fc8c1187003e1fc0067c00000000000366cf9f019b0f972e7cd9b3e7d19ffe7cf80cf83366cf9f3e7d39f4e272e5cf87cb9f3f07371f1e3cfc7e0e1cf9fa00e5c39f3e7e2f47cfc6cdb36633199f4f1f939fc03fff03f87f162c58b00264c993162c58b0026000b00000000000000000000000000058b00168b160002c58b4162c162c58b161c5c2c38b8162c58b058b162c5a2c18b162c19b266c98002c1602c580b2e231186c26000b0580b1602c582c160b05800b4058b000162c5a02c580b0e2e161c5c0b160b162c58b262c18b162d058b162c162c58b264c993058ec58b0162cbf7000582c3e1f0984c058b0162c00160b0582c160b000162c580bfe0b160b162c582c58b162c9ff162c58b264c993058b162c162c582c58f058b560b164c582c5802c5ab468d393264c982c58b2fdc58bee0b000582c160b0582c160b0582c160b3f87f0fe01fff82c58b1608c0162c58b467cfa300400c6002303f87f0000000002f80000000000000b1601b0e01c5874606e0e1c0da2c58b166d000e1cdc07366cd86c38b0e1c3870e6e0e0cd9b0e0c0016230388c0d970365c3607000582c0e070d8ecd9b0366cdcf0381c003f87f3f87f038b0e2cfe01fff82c58b166c387460000b0800c607f0fe0000000005f000000000000058b162c38b0e2c387161c38b160b858b160b458b0e1c382d0e070e2e161c587161c5870e1c3871707062c987062c58b162c58b168c387462c165c582c587264c387161c587161c5870e1c387058b0e0b161c3870e1c587162c58b161d187161c38b161c587fe7c587d566c581d0e0b167d17070387570b0eacfab0e4c38b0e1c3870e7d0e0cf9f0e0c5a33e2cf8b167cf870e8cf89cb9f13970e7cf870e2c38b0e2c38b0e1c3870e2b561c56bc3870e1c39f0e9c58b162c39b0e8c38b0e2c0e1fcfe7f3f86c359fc000000fe07f0000003f9fcfe7f00000000003f87ffe1fff9fc0000dff3f9bfe7f166c59fc5ff17fcfe8cd9b3f9bfe6ff9fd18b16ac36373f9fcfe7f058dc46230d86cfe7f3f9fc160b118cc00003fff03f80b00000e22c5a7f0fe00301162d264c9930000000000000000000000000005ff00016000230380b162c580000c2602c58b164c9932600000000000000000000000000002ff8b1602c58b00162c162c58b161c58b161c59b058b058b162c59b160c58b160cd93364c00160b0162c05970b85c2e13000582c058b0162c160b0582c0058b16000b1602ff8b0e2c58b0e2d582c582c58b162c98b062c58b060b160b162c593264c982c162c058b2fdc00160b0b85c26130162c058b000582c160b0582c000005ff0016000b162c5808c0e0002c58b160031381f267c980000000000000000001ec08600000000b16007fe1c3807161d1870e1cda3162c58b366c0039b0d87161c3870e1cd9b0e0cd9b0e0c0016230388c0d970365c3607000582c0e070366c0d9b0381c00000003ff0e2c38b001600b00d8002c38b0e1c3870e0031380000000000000000000001ec086000002c58b161c587161c587fe1c38b162c162c58b16070e1c5a7162c38b0e2c38b0e1c3870e2c587062c987062c58b162c58b165c3872e2c165c582c587264c387161c587161c5870e1c387058b0e0b161c3870e1c587162c58b161d187161c38b161c587fe2c3e6d39b16070e1c58b162c39f0e4c38b0e1c3870e7d387067d387062cb9f165c58b2e8c3872e7c2e5d185cb872e7c387161c587161c5870e1c38713ab0e1f4e1c3870e1cb872e2b260f262c58b163c7d131e4e47875162d47a3e898f26c8b162c7ff164c58b1e0c9830991d2e8f0783d1e8f266c9ab1e4c79b1e3e898f27075168f458b1e4d47a2e098f26c8f1e3c7ff1e4c78f263c783260e27374ba3e1f0f1e3d1e8f2613364c39307931e4c7c4d1e2c9a8c79b1e4d1e130e3e1e3c78f264c993264c9831e2c7c4c78f263c9931e8cd9b464c264c984cb931e3c98f468c793264c98f263c98f09931e13263c78f1e3c78f1e3c98f263c98f261b17fe5a4d164dfecd0038b0162c58fff42c5a2c23a02c5931e2c58b161ff8b0e2e19f160a7458b168b162d4580b8e2c58b1ffe858b162d8e2c098b01e2c387162c5938e2c58b0165ef8b162c58b162c593160b160b8e2c58b1ffc3c1e162d162d8e2c98f162c58b162e19f16371ba9d160b058b168b162d4582c5807058b162c7ff0f07858b8e2d162c58b1e2c582c162c5938e2c6e37177c582c162c58b162c58b262c584d264c582c58b162c268b164d163d58b268f89871f0f162c78b264c593264c18b162c262c58b164c793263c5df164c264c984cb93162c98f56ac793264c98b162c58b09931613262c58b162c78b1e2c98b262c98b260b160b362c7ff1f0f858bfe2c58b0583c5a2c5ff166c58b1b8dc160b162c58bfe9cba70fedc162c6e374b82c582d98b162c7ff1f0f858b162c58b162e38b1611c58b01e2c58bfe2d98b162d9c716371b8bbe2c160b162c58b458b0e8b4160b164c980705a8b264c4164c78b0e8751c4e160c983162ff8b262c5a5d161325a2d160b058f1e2d0e93264cda930e1cda13264cd93264cd93261d0e8f1eae271b162c193260c98f27fc7931e3d2e9789cdd269389c4c000010580400101c05c2e0000187c058b162e268e00000000000000000000000000fe9326ff8edc49a3ffa4d264dff1db97449a2fda2c58b161c787161c5871e2c1e3c3870e0f458b162c7a2c0e0c3871f0b0e6c38f0e2c3870e1c38f83a3cd87062cd9b163c58b1e3c3871e3c1e5c783c787366c387161c587161c5870e1c3871e3b1e3c383c78f9e1c3870e1c7871e2c58b161c587161c587161c38b162d162c5a3c3871e2c0e2c382c58b0f070e1e167c58b162c58b162c58f0e1c79f3e7cf87058b162cbe1c38b0e2c38b0e2c3870e1c38b0e2c3870e1c38b0e2c58b162c38b0e2c38b0e2c381c18b162c168b162c58b05c1c1870e2e161c587167c38b161c3870e1c581d167c383162c58b162c58b1e1c38f160b2e2c162c39f3e1c38b0e2c38b0e2c3870e1c382c587058b0e1c3870e2c38b00005800b05800006c3602c58b1606c000d86c058b162cd9b366c00000000000000076000000000000082c0200080e01e0f00000c0e01c3870f070f000000000000000000000000000b162c587161ff870e2c587161c7870e1c78f162c58b1e3c58b162c39b0e3c38b0e1c3870e3c787063cd87062cd9b163c58b1e3c3871e3c18f2e3c18f1e1cd9b0e1c587161c587161c3870e1c18f1e1c18f1e1c3870e1c7871e2c58b161c38b161c587fe1c587161c387162c58b162c58b163c58b0e2c38b0e2c3870e1c38b161c18b3e1c18b162c58b162c58f0e1c78b062cb8b062c5876f0c387161c587161c5870e2c387161c18b162fd87160df8b161c3870e1c587162c160f162c781c78f0e0f162c58b1e3d18f0078b163c368c1e3c78f1e3c78f3e3c160f000783c1e5c1e3c461b0582c001e0f0783c1e0f00 25 33554431 10 1023
def hc_37_9 : Nat → Nat := unpackHintV5 0xb9e2c7db6762ad3120b613615ac670d545e7569034b143313a9f7e86ce126b65f545129d97491c8c9488a16a37c3251529ae8a002544113be141b1d061cfc7facd8be10719e28b7eea9daa73428338d8325c07992db7d306c5c58b57d2c5a3d206cf04b964dca9b016961781a26b2ca51555703a7f8acd29e5788cda0642370d9f15818eee27271698235d8b719f93ccc941a261fca92e22b7161e3cca05c264ce8d124e4640fbaae07789923884d017932c0911ae03aeb68180d5a092cb683066400bb320000176 0x39b36231e6c38b3623fe6c0f078d9b458b519b466e8f9b3e4e80361b46acd81b466cd93466cd9f26231188c3601b0d86c361b0e41e1e2c7ff1e2c3c1e363cf8f47d131e4c7d0f162c78b162c58b162c58f1e4c98f367c788c463cb9f1e0f078b1e2c7800b162c3803ff8783c04c0e01f0f802c3e0b0983c00162c267c000000003d8130058b00168b160002c58b4162c58b058b162c5a2e161c5c0b160b162c58b3e2c18b162c18f368c78002c1602c580b2e23078dc36000b0580b1602c582c582c582c16002d0162c00058b1680b1602c38b85871682c58b160b162c58b3e2c18b162c182c582c58b163c78f1e02c580b2e000b0583c1e370d80b1602c58002c160b160b160b05800b05807058783c2c58b1ffcd8b3e2c098b262c058b162c58b1e2c58b162c58b1e3c58b264c59b3e2c3637165cf8b0582c58b162c5b3162c98b162c058b0058b162c58ffe2c58b160b162c582c58b058b1e2c162c162c58b1e3c78f058b262d382c162c0162c78f1e3c162cb8bee0b36dfb9b000582c162c162c160b17ec162df82c160b0582c21800b0e2c5808ff8783c087c163f2381c03e1f00d8430058b0468c09c30f9f0000000000f60fc000fffc0fe02cfe1fc080458b40000f88b168f1e3c780000000000000000000000002c5807058b162c7ff0f07858b3e2d1604c5931602c58b163c58b162c58b164c98b3e7c58dc6e2cb9f160b058b162c58b162c98b162c058b005c2c58b1ffc5c2e058b162c162c582e1e2c162c162c58b878f8162c98b4e0b058b00162c5c3c7c0b165c5f705f76fddb8002c1642c8582c162c162df82c160b0582c0162c0a0f078218b162c5c3160c18b162c1d02c58c3458b162d61a2c183162c5a0d878f800167701389c160b0582c162c0e1c38b161ff8783c1c3a2d162c5935168b0262c9a03c58b0ffc587162c058b05833e0c6e3753a2c160b162d162c5a8bff1c59f862c0e0b162c596c58b163ff8b168b458b168f1607160b8f070f02c0ea2f7891c58b17fc5c33e2c161c580717bd4e8b1b8dc58b458b16a2c160b058b00058b0f07a8162c167d161c18b162c58b162c58b170f1f00b3e7c38b161e1c7162c58ba0161f160b4e9c02e1700582c58b0582ffc306e273e0073e05b005ff00590700000f87cf808b168f1e3c78001cf802c58f1e000000000002c5802c17fc3c1e167cf8b0e0c58b162cf82c588b168f1e3c78b367c38b161e180b163c780b0f8b059f4e170b802c160b0580b174009c58b4f54002c22180430b800002cee44043001810c2e003018000000b16002c58b160010b05d0ba163e858ba058b058b162c58b162c58b16ce1e3e0001602c058b016dc880000580b0162c058b220582c00058b162c0058b0008582c7d0b1742e85d02c582c58b162c5b3162c58b170f1f0002cbe2c580b16dc0580b220000162c058b01602c88160b00058b08381e0f007360cc38b162c3d070f401d99b660cc38b162c3b3a0e8c3a3a0000161103300e0cdb80766000b059102f00e0bd78075e000b1612307c2e066cd9b308e2c58b1748d1a34740cd9847162c58b6748d1d00000b08823b706e11c198002c16440bd782f5e0bc1780000055000b175400002c000206e00000002c06e04040370198000000000000000000b0587118230e0004c0268c00267c58b162e268e0000000000002603058b162c582c588c472383e8c00009808d18000000000b000058b162c0100581001c000982c58b164c993260030980000000000000000000000000000b00e2c4604c38001f00003e7d162d91a38000000000000f80c582d1682c588c471f8468c0000f800000000000200082c0200080e0c2d0000187c1162d919f80000000000000000000000000045848c61698cf88b16c8cfc0022441f0f80089107c5e0000002c58b1600802c0800e00007ff82c58b167d19f46000c0fe300000000003b80ec00000000000000000162c058b0058b162c582c162c058b1e2cd82c58b162c58b27fc58b058b166c58b162cd93364c162c59b0162cb8b360b0162d3a3469c99b364c00160b17ec162df82c160b0582c160b0582c003fff03f80b0000458b43f87f003622c5a6c99b267f0fe00000000000000000000002c580b1600b162c58b0582c580b163c59b058b162c58b164ff8b160b162cd8b162c59b266c982c58b3602c597166c1602c59f3e7cf93366c98002c162c162df82c160b0582c160b0582c3c01c3807161d0e1c3a0b1600070e1e00e1c03870e1c3870e0c3870f01c38736070e1c3870e1c38070e01cb8002c46070381c0e01c38070e00070381c0e0703800b8582c58b058b168b0e2c162c58b160b4587170b162c58b162c58b162c18b362e162c58b162c58b364cd93160b2e2c162c58b162c58b162cfa33e8c99b364c582c58b058b162c58b162c58b162c58b162c58b162c58b368b0d9b160b0da2c59b458b162c582e361cdc2cd9b167c58b3e6cd9b066cd9b459b366cd8b362c59b366cd9b361b2e6c365c59b362cf8b167cf9f3e7cd9b366c586cd8b0d9b162c58b162c58b166c59b166c59b166c59b0162c0058b162c00058b058b162c59b162c58b166c162c166c58b162c59b162c58b166cd9b366c00160b0162c059b0f87c361b0001602c058b0162c160b0582c0058b0162c000162c059f162c58b167c162c162c58b166c58b162c59b058b059b162c58b364cd930597c58b0162cf8002c161f0f86c2602c580b160002c0582c160b058002c5806cd81f162cf81b366cd81b3e2c58b166cd801b361b162cd9b366cd9b366cd9b366cd9b36000b0f88c4606d181b361b0d8002c1606c0d81b3606cd86c360000007c58b3e006c58b366cd9b36000000006c00000005806c03601b00d806c0000000000000000264c058b0387038b161c027fc984c983068c9a3068c993162c9c4e268c9a3a2713060d19347038046230b84c26130984c0f9f03870d870e6c03ffcf87cf9f067c19f3e8b16d0e468d1a3a8723060d1a34703811a301188c4623118cc5e2f005ff000fa2c5a02c364c068c463d18f11a303f9f000267c000000000021800bfe02c4608d181fcf8133e07d162d19a3468d180000000030016001ff80b3f80073610c3e2c590d1a32180000000002c5802cf87161cd82ff9f0f8b3e0c583167d3e8b162c5a9f4583062c58b41b234701f1600b0f87c3e0b0582c162c003ff00218b162c5c1c3c02c161b0d870187f860001e180000000000430162c0d9b0e6c0e2c3ab00e0cd9b0458b162eba6e0e0c387870073610c38b0e1c3870e010cf8706000b1b81c460dcb8372e37038002c16076607660cd78335e0703800b000ffc0582c3607f6601d9833162c58b91a3866000000000c000160b0e230461c0fe4c019302613162c58b89a38000000000058b162c3ab0e2c38b0e4c584c993362c268b161c38749a1c1870e4e161c987261c5870e1c387170709930e0c5d7ae2c98b164eb870f5c984cb9309930e4c9870e2c38b0e2c38b0e1c3870e13261c264c3870e1c3930e4c0580716230261c0fe7c0019f003e1f3e8b16c8d1c00000000002c4607f3e003061fc607d162d91a3886000370060000cc018004cf933e1d587561c9873e7c567d581c3933e4c387567cf9f2687261d0f070e1e56ae19f4e7d39f264cf9f0e1d39f3e7cf874e7c387561d587261c9870e1c387567c3ab561c3870e1cf874e4cf933e1d587561c9873eac566cf9b3e074383262cfa4e0e0c387571f0e7c3930e4c3870e1c39f4387cf87067d39f4e7c9933e7c3874e7c4e5cf89cb873e7c387561d587261c9870e1c38715ab0e2b5e1c3870e1cf874e7f3f806c0d807f162c58b3f9fcfe7f00582c0d9b366cfe7f3f9fc0361b0162c58b003f9fcfe7f00000000003f9fcfe7f000086000000001fcfe7f3f801fcfe7f3f800b162c581b0362c58b166cd9b367f3f9fcfe0000000007f3f9fcfe000000000070e2c58b459f778783c2c3ff0e2cf8b1746c59b1740b16070e7c58b162c38b0ffc583260d2e970f82d168b0582c58b058b03870e2c587fe1e0f070e8b458b164d45a2c098b2681b161c38b0582c19f062db8dc6ea74582c162c5a2c5fb16a2c79b1e3ff8f1e3cd8f361c7d230e1e079b1162d0383e91870e40f1e8c1c3064c78f0f83d1c8e461707c8c7af1f43c78f0783cfc31e8f4fabcf1f3f47cf9f8f9cdd073e1c5d06c386c587367cf9f3e7cfab3ffcf833e0d3e9f3e7c3e1f4fabc6633 25 33554431 10 1023
def hc_37_10 : Nat → Nat := unpackHintV5 0x9efc4b9e7c209d843e9c38539ba4259b102599ec4998c84997d83c96cc4394988d923c9791b42291082b8f68688da4718b289f8b04098ae00989f43b89083b87107e8430b882d05880ec797ee4827c50a57ba42b7b381b7a802e79903c78d82e77b84876306275c41b757c1275101b73686a72f41d72043c71403170902c6f30586d387e6ccc1b6c84126c181b63722a6040cc5991ac53618c4e7d394875824255883bd5a0360574308d5e2959cd2225cd1af1cd16a1140dca3608555d000215 0x78f1e4ff80f36a7c7ff06072dc706dc19f7f8b1b9fc5ef069f0e7c3ff1b8b019ffe9c6e0cfff262c6e0b11c0cfff05a717831bef2467ff936e2f3f8dc0f1c3b78e1c5effe371bc76ece380000055470f1c3802c3f9000b05b70000026e3e0d9b0a24fb547cf833e0eabfc40f85d117f470705dfe467c0f270000003c1e0f9f067c18001f00011a31e7f078f1e4c99b363e98f1e07d19f3ffcfa3139f3f8f1e7cf9f366cfffa1e3c366c1f678f830dc3e5e1fa3e0cf9b4f2f8366c43875bb706836202613178bdbb7018303a1d6edc39f53e1d3e7c88f9f0b85cf9f178bdbb728038704607030582c5e2f0d9b0060c8387850160b8e0bc8ebd79420c1a3c7910f368341972e170b83c1e3c79f1ffd19f1e3c5106060e0740c78f0b85c1e0ffe85c0b83062d45835160db8b8e3706fff78bde2c5b71b9fc58b6e2c0378b171ea800000002e5c0e8741a0d880984c2e17fe83727fd0bffdfbc12869220180c79f1e3c2e170783ffa13027fd062c38bde37ffff78bde1c5871bff0e2c38b00de2c5efaa00001987f00018309930e8743a1d220b85c9930984ffa0dc9ff427ff7ef0458b17fc58b458b162d162c58b162d162d438b162c3a6c58b162d162d4d8b062c5a0cd93364c58b162d162d418b162c1a5cf973e5c997545a2d55068b41a2d168b45a2d168b0000000000f9b3e6c000000000000000155541000000000000010fe7f005807f162c58b3f9fcfe7f01188c058b162cfe7f3f9fc03601f367cd8001fcfe7f3f80000000001fcfe7f3f80003f000000017fcfe2ff9fd18b16acfe6ff9bfe7f162cd9fcdff37fcfe6d19b058dcfe7f3f9fc46231b86c160b3f9fcfe7f118cc361b001fbf0d9b0468c0dff367f0da7139b466cfe6cdff04e9cee8d1a7369d39b0001f8231986c3633138281c38870e8029f467cf9f3e8c1833e7cf83119f1162d8fc8cf9f3f47e460c19f3e7e0701f3e01f0f807c3e231987c5e82c58b167ffe7ffe7ffe7ffe2c0267ffffffa31e7c788c58b3ffffffcfffc0261fcd9f01627fffffff000fffffff0000363cf8f1ffc78f1e7c78fa3e3f3c0f3622c5a0f07d1f1e40f1e7cf9f3e3c78f3ffc1e4c780f1e7e3f1f3e3c2e0f8f8f5e3e8783c1e233e22c5a0a7d1a38f9fa0d9b1162d3e8d19fa3e7c393a00503e8cf9f3e7d193467cf9f261f0f807c3e01f1788c66202c0058b162cfe7f3f9fc0058b162cfe7f3f9fc00f9b3e6c000587f3f9fcfe000000007f3f9fcfe000000008b007a305162d407a3468c1458b162d40119f1162d1e7d19f3e3c79f468cf9f1ebc00441180f0468c07a30f87c00441180f0468c07af0f8bc004581b3622c5a04cd828b16a7c9a33e7c9813666cf828b162c5a9f3e4d19f3e4d78000221f0f81f02607cf8133e0022231981f02607cf8135e0022c03eccf9f05162c58b511a31162d3e8cf9f3e7cfaf03e7c1458b500f9f467cf9f001103e7c0f9f0f87c0f81f001103e7c0faf118cc0f81f0000005500553e7cf9f000001046001f000000040404602300f807c000000000000000001f0f0e00b362c782c58f45871e80f1e0003c38f878b163c366c1e3c7831e7c7831e2c58f1e3c78f0001e5c078f058f07a30783c461b00078ec78f01e3c7cf0582c1e0f0783c000e6c163c58707ff1e0783c6c7931e4c7d1f1e7c7d0f162c78000b163c793263cd9f1e231185c1e0f0783c1e0b362cd803e361c0da2e162d1a03cd80f162c780230e3e0d9b158b166d19f360d19f360c79b463c00168c468c11970465c460f1186c00160b0468c11af0783c361b00 24 16777215 10 1023
def hc_37_11 : Nat → Nat := unpackHintV5 0xe6d01f9b400e6d0039b400e6c00b9a207e6780b99a02e6301f98802dba5434554ac7550303cccc0385eef48dbad082dbe7bb3f982bfa82abca128bf1a9e226e73e2597b2a65ca118d3cfa29a5a89e8421c65a84d921eb7407759c1db61075f075c8c786f6169b3c4e63c499647554e7555234b448205915e55433920fea723bd9e8eb2223a105cdca5d364074c3aab2fd88894d5520ca346dcab11a4e843818104050320780a11381cc5c03f1a00007e 0x1fc6e0dc164fffffffffbfff9fff8bfffcfe7c7a31fffffffe2c5ff164c58bfffffff0b85fffffffc160bffffffffffffff162c58b3fff3fff3fff3ffffffffff463cf8f162cfffffff3fff0367fffffffc003ffffffc00fe7f3f9fc58b162cfe7f3f9fc58b162cfe7f3f9fcf9b3e6c00fe7f3f9fc000000fe7f3f9fc000000000000fe1fc00f9b3e6cfe1fc00468d1a3367cf9b000000000018b038b0e28832c1c38b0ffc06030b85c3870381d162cf89c58b0171e8f8b058b0162c5a74e02c58020c1b030700b16000000000b162883030707161c380c06170b81c0e0b1601c161e0f0b162c58dc6e0b058b1602c5810b05c2e058b058b162e1e3e058b00162c5c3c7cddbb76e0002c059102c160b0582c581c38783c2c3ff161c58b0162c1b8dc160b8e2c58b1601c582e3c1c3d1c58b17fc161c580717bc6e370581db80002c5802c582c58b160b160b162c59b266c982c5802c59f3e7cf93366c98000b0160b0582c160b0580022c5a8c7a31e000000002d160002c58b17070f00000000000743a1e0f00000001fcfe7f3f8b162c59fcfe7f3f9b366cd9fcfe7f3f8b162c5801fcfe7f3f8000001fcfe7f3f80000000c181d0e8743a2c59105c2e0b05a3839b9afe9c5104387660e1c3870180c2e170381c0038b161c03c1e000000000041836060e00000000014583fc162c458b4162c5931162d264c99311600b55a346ac993264c0044160b0582c160bfffffff166c58bffffffffe2c59fff83fffc5fffe7ffe2cdfffffff87561cffffffff87c3fffffffe0b05ffffffffffffff87366c3fffffffff0e1cfffc1fffe6ffff3fff3e2c59f366fffffffc4623fffffff0d86c000000000058b162c0000183060c183060c00000000002e1310038b0a162c587fe2c38000b8f41c38b162c58002c582e38783c2c58b16371b82c160b1601c161e0f0b0582c58dc6e0b05ff6e0dc6ffef973f97be2c3ef163c381c5af0ffc2e171162c0e2c1602e0e1e662c58bfe07038dc6e2c582c0ffdb83703ffffffffffffffab162c79fff8ffffcdfffe7ffe3c7fffffff8f27fc78f1e6fffffffc2e0ffffffff0783cd8f2869220180c78f1e4ff8f3e170b83c1e6cd83cd88b1683c1e13099f467cfff3e7c2e171783c788f41e3c78f478f4993264d1e3d1e3c78f5366d1e3d1e3c78f264c99347a3d551e8f47a3d1e8ffe1711098ff14411e6d98d8f0180c2e170783c78f284387504583160c8888058b00418360e1e000000015451060e1e0600d16bfd44544458b162c060c438750e1d820b85c160b 22 4194303 9 511
def hc_37_12 : Nat → Nat := unpackHintV5 0x3fe07 0x3fff 6 63 3 7
def nh_37 : Nat → Nat := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (hc_37_12 (Nat.sub p 768)) (hc_37_11 (Nat.sub p 704)) (Nat.blt p 768)) (Bool.rec (hc_37_10 (Nat.sub p 640)) (hc_37_9 (Nat.sub p 576)) (Nat.blt p 640)) (Nat.blt p 704)) (Bool.rec (Bool.rec (hc_37_8 (Nat.sub p 512)) (hc_37_7 (Nat.sub p 448)) (Nat.blt p 512)) (hc_37_6 (Nat.sub p 384)) (Nat.blt p 448)) (Nat.blt p 576)) (Bool.rec (Bool.rec (Bool.rec (hc_37_5 (Nat.sub p 320)) (hc_37_4 (Nat.sub p 256)) (Nat.blt p 320)) (hc_37_3 (Nat.sub p 192)) (Nat.blt p 256)) (Bool.rec (Bool.rec (hc_37_2 (Nat.sub p 128)) (hc_37_1 (Nat.sub p 64)) (Nat.blt p 128)) (hc_37_0 p) (Nat.blt p 64)) (Nat.blt p 192)) (Nat.blt p 384)
def f_37 : Nat → Nat × Nat := unpackForestF 0x2ff4797e26cae9a6570d12b629956b7caadba5405b29b6c94db54a58b6522d92916a946a5fa2a3e50f1b2872c1383619c1b04e0d46706a1373689b5b84d49766a2a134a5e9a1a9cd0d4a682672b9609452a49ad7e4c48925a649112a486df23f6971d5808e1aa46adf22eaf914924889a9c4494e1e2d907464835b641ad920d6b906b548349cbee4edf7266fb3547d5223ea525ebaf8f22547752a3b8581d38c8e994471922374511a96d0d4370695a432cd918b2b8c52396291ab128fd89476c4a3762519b10d258868ac414460ca230093d80486bf1645f1b22f6d91794debca6b5e533af298d70488b7b7c5b9222d8d215aae0ab370524be290db9486cca346e51a3328c511416f89eb654f5aaa7a0e93b6a89797c4b9b32591b92c8cc96144491be242d95216aa9083a4649422d5b1128da8946c448b021b1650ccec86351431a4a135990969284a4942522a12525086c88426541daa20e955044da7fa653f9aa1fadf0fd4fa7e9703f12a9f55b8f94da7c9603de371ee9b8f68c67b4623d9b31ec50cf5ade7ad673d1a49e6d78f36ac79a393cd1a9e64e4f24b6792573c1b11dc96cee4ae7536e3a91a1ced88e32e07056e37cb81bcd90da6c86cb6435e2c9af154d76b26b95935a349ab164d54ac6a85a353389a91b8d448c6a244350251a71f8d34886947e34a391a4d10d248868a563442d1a0d2ccf6c667563331a49955f0ca6b264c7c325a49915c4c86ae63d6331ab898cdf4c66f86303a316b918b5c0c56fc62b7c315b7188df0c46dc61471305b2180950bf4f85f9702f9aa17a910bc6885da442e922172d44b94d85bd6e2d62f96b16cb58ae5ac532d5ad96ad4cb56965ab432d1b4962dc4ae6a856d772b5b695ad94ad6ba56b552b5aa15ad34ad2765683a2b1bf158dd8ab6dc5547b2aa39952910a86885424429c2d14adb8a46b65235328738142db0a0cf050670281b6140d709f6dc4f2442752313a9109d2964e84a26a37134dac9a6c64cb6e261b212f9f8976a84b37c258b812b9d8956a847b6e236371185808b6dc44a64222b7110950876f843a7c21cb810c958864a84305a20eb31071b8822c840954200a20fe5107e2883e9641f09a0f71cc7b8b23d9541e89a0f39c0798c23c96c1e1af0f04d0772883b1341d5198e897c744a639c5b1c4aa0e05f06e288361441aca20d35c4696bc349341a2388d05f0668b2331541949a0c99e064ce03216c18daf0c64d06228830934182b70c09ac604662fa6b17d338be97c5f4a62f56f17ab38bd1ac5e8c62f45b179310bc9685d2ac2e85a172360b85105b2882d164165b60b24d058ae02c17c15c9a0ac51055ce42ab6c1549a0a88cc526dc2926b146358a318c516c427144135a589ad1c4d28c26944134250991a44c2c825b5e12c9a0951c44a2f824b5e1249a0919f8488fc2414411f3f08f9c8476fc239341193688c9944647e232331152e88a8fc446dc2226f1113588899c444c621c6b10e31886d88434d421164104aa0805f03f2a81f1640f49a0785f03b2681d1540e49a0705b0372681b24f0d92186a93c3548e1a5660d2370689ac33ace19b620cd350651a4322c818c590c4aa0611c4302f817c590bcaa05c5102d8de16c670b4a305a5102d0941647e0b0a20571f82b28814b4b0a5a18511b8286d61436309eb584f58c276dc13469098b204b164252a812471090be047164232a8111440863784319c2128c10944084250411f8202880fc7e07ca203d1b41e8ca0ec5d075a58391b81c6d60e36306db7034d641a4aa0cd6e0662f032d2c196920ca4b06523832914192960c3610613683058017acc0bc5e05e2e82ed2c176920ba4b05d2382e914172960b84a05ab782d58c166be0b35e059ab82c8ec1646e0b2350589d82b5bc15ad60ad67056b182ad7c156bc0ab57055a682a8ec1546e0aa350549d82a0e8146dc0a3660511a826dbc136dc09b6a04db3826d98136c409a3b04d1b8268d4132760946f04a3582519c128c60945b04a2c82515c126d609363049ad824d641269609343048ad82416811ade08d630463182316c118a608b6e045330229781149c0846f04231821184108be08453041b1820d84106a60834b041a1820978102c607d6f03eb581f59c0fac607c6b03e3181f16c0f8a607b6603d3701e9780f49c0792803a3781d1b80e8d40746703a3301d1880e6d607363039a581cd240e29606c6b0363181a9b80d4cc06a4e034940195a80cac40636b031b1818d440b8d605c6302d370169980b4bc05a4e02ab78155ac0aace05563029b7814db80a6d405367029b3014d880a6be0535e029ab814d480a27604d6f026b581359c09ac604a6e0253301297808ade045630223181116c088a60436f021b1810d7c086b604357021a9810d3c086860415e020a70104d807ade03d6b01eb380f58c078d603c6301e2d80f14c076de03b6b01db380ed8c076be03b5b01dab80ed4c0769e03b4301caf00e5380726c0356201a3580d18c066de0336b019b380cd8c0669e03343018b700c5980629c03136016b700b588058d602c63015b780adac056ce02b63015a780ad0c052dc02966014a700a4d804ade0256b012b380958c046de0236b011b3808d8c046be0235b011ab808d4c042dc02166010af0084d803ade01d6b00eb380758c038d601c6300e2d80714c032dc0196600caf00653802ade0156b00ab380558c028d60146300a2d80514c022dc01166008af004538018be00c5b0062b80314c016b600b53005a5802d0c014be00a5b0052b80294c0149e00a4b0052380290c0147e00a33004ad80254c0129600943004998024ac012460003f 10 11
def ch_37 : Nat → Bool := dagCheckNodeV5 fullMask g_37 ep_37 5 31 bds_37 770 (dagTraceF fullMask rootStock 11 f_37) cur_37 nh_37
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV5 fullMask g_37 ep_37 5 31 770 bds_37 (dagTraceF fullMask rootStock 11 f_37) (cur_37 0) (nh_37 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 64 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 64 128 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 128 192 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 192 256 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 256 320 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 320 384 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 384 448 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 448 512 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 512 576 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 576 640 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_10 : treeBlockF 640 704 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_11 : treeBlockF 704 768 ch_37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_12 : treeBlockF 768 770 ch_37 = true := by decide +kernel
theorem nj_37_0 : ∀ i, 0 ≤ i → i < 64 → ch_37 i = true := fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 128 → ch_37 i = true := block_join nj_37_0 (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 192 → ch_37 i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 256 → ch_37 i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 320 → ch_37 i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 384 → ch_37 i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 448 → ch_37 i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 512 → ch_37 i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 576 → ch_37 i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 640 → ch_37 i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nj_37_10 : ∀ i, 0 ≤ i → i < 704 → ch_37 i = true := block_join nj_37_9 (fun _ h1 h2 => treeBlockF_at nb_37_10 h1 h2)
theorem nj_37_11 : ∀ i, 0 ≤ i → i < 768 → ch_37 i = true := block_join nj_37_10 (fun _ h1 h2 => treeBlockF_at nb_37_11 h1 h2)
theorem nj_37_12 : ∀ i, 0 ≤ i → i < 770 → ch_37 i = true := block_join nj_37_11 (fun _ h1 h2 => treeBlockF_at nb_37_12 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 770 → ch_37 i = true := nj_37_12
theorem lb_37 : LowerBin fullMask rootStock g_37 12 :=
  lowerDagV5 (kn_cons lb_0 (kn_cons lb_1 (kn_cons lb_2 (kn_cons lb_3 (kn_cons lb_4 (kn_cons lb_5 (kn_cons lb_6 (kn_cons lb_7 (kn_cons lb_8 (kn_cons lb_9 (kn_cons lb_10 (kn_cons lb_11 (kn_cons lb_12 (kn_cons lb_13 (kn_cons lb_14 (kn_cons lb_15 (kn_cons lb_16 (kn_cons lb_17 (kn_cons lb_18 (kn_cons lb_19 (kn_cons lb_21 (kn_cons lb_23 (kn_cons lb_25 (kn_cons lb_26 (kn_cons lb_27 (kn_cons lb_28 (kn_cons lb_29 (kn_cons lb_30 (kn_cons lb_31 (kn_cons lb_32 (kn_cons lb_33 (kn_cons lb_34 (kn_cons lb_35 (kn_cons lb_36 (kn_nil))))))))))))))))))))))))))))))))))) rc_37 nc_37 (by decide +kernel)

def wg : List Gate := [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [16, 17]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4276808392 * 2 ^ 32 + 4271958144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276808392 * 2 ^ 32 + 4271958144)) (13 - 1) := by
  rw [show canon fullMask (4276808392 * 2 ^ 32 + 4271958144) = g_37 by decide]
  exact lb_37

end PEqualNP.Outside.L_meta_90421

theorem PEqualNP.Outside.L_meta_90421 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4271958144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808392 * 2 ^ 32 + 4271958144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_90421.table2_from_lowerBin (4276808392 * 2 ^ 32 + 4271958144) 13 PEqualNP.Outside.L_meta_90421.root_lb PEqualNP.Outside.L_meta_90421.wg 18 rfl PEqualNP.Outside.L_meta_90421.wfits PEqualNP.Outside.L_meta_90421.weval
