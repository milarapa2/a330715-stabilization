import Init
set_option autoImplicit false
namespace Stabilization

def Rec (a : Nat → Nat) (c : Nat) : Prop :=
  (∀ n, 0 < a (n+1)) ∧
  ∀ i, a (i+4) = a (i+2) + (c + a (i+3) % a (i+1))

def d (a : Nat → Nat) (n : Nat) := a n - a (n-2)

variable {a : Nat → Nat} {c : Nat}

theorem splitD (h : Rec a c) (i : Nat) :
    a (i+4) = a (i+2) + d a (i+4) ∧ c ≤ d a (i+4) := by
  have e := h.2 i
  change a (i+4) = a (i+2) + (a (i+4) - a (i+2)) ∧ c ≤ a (i+4) - a (i+2)
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem step (h : Rec a c) (i : Nat) :
    d a (i+5) = c + d a (i+4) % a (i+2) := by
  have e := h.2 (i+1)
  have f := (splitD h (i+1)).1
  have g : a (i+4) % a (i+2) = d a (i+4) % a (i+2) := by
    rw [(splitD h i).1, Nat.add_mod_left]
  rw [g] at e
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem late (h : Rec a c) (i : Nat) :
    d a (i+10) < a (i+8) := by
  have z := h.1 (i+1)
  have b := splitD h i
  have e := splitD h (i+2)
  have f := splitD h (i+4)
  have u := step h (i+4)
  have v := step h (i+5)
  have u' := Nat.mod_le (d a (i+8)) (a (i+6))
  have v' := Nat.mod_le (d a (i+9)) (a (i+7))
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem loss {x m : Nat} (hm : m ≤ x) : x % m + m ≤ x := by
  rw [Nat.mod_eq_sub_mod hm]
  have e := Nat.mod_le (x-m) m
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem necessary {x y z u v : Nat} (hu : c < u) (hv : c < v)
    (hy : y = c + x % u) (hz : z = c + y % v) (bad : u+x ≤ z) :
    u ≤ 2*c ∧ x < u ∧ y < v ∧ y = c+x := by
  have h1 := Nat.mod_le x u
  have h2 := Nat.mod_le y v
  have hx : x < u := by
    by_cases t : u ≤ x
    · have l := loss t
      (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    · (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
  have hvy : y < v := by
    by_cases t : v ≤ y
    · have l := loss t
      (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    · (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
  rw [Nat.mod_eq_of_lt hx] at hy
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem tiny {x y : Nat} (hc : c ≤ 2) (hx : 0 < x)
    (hy : c ≤ y) (hs : x+y ≤ 2*c) : y % x = 0 := by
  by_cases t : x = 1
  · rw [t, Nat.mod_one]
  · have u : x = 2 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    have v : y = 2 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    rw [u,v]

theorem nine (h : Rec a c) (hc : c ≤ 2) : d a 8 < a 6 := by
  have b := splitD h 0
  have e := splitD h 1
  have f := splitD h 2
  have m := h.1 1
  have n := h.1 2
  have t := step h 0
  have s := step h 1
  by_cases bad : a 6 ≤ d a 8
  · have w := necessary (u := a 4) (v := a 5) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
        (step h 2) (step h 3) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
    have r := tiny hc m b.2 (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
    rw [r] at t
    have lt : d a 5 < a 3 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    rw [Nat.mod_eq_of_lt lt] at s
    (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
  · (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem ten (h : Rec a c) (hc : c ≤ 2) : d a 9 < a 7 := by
  have b := splitD h 0
  have e := splitD h 1
  have f := splitD h 2
  have g := splitD h 3
  have m := h.1 1
  have n := h.1 2
  have t := step h 1
  have s := step h 2
  by_cases bad : a 7 ≤ d a 9
  · have w := necessary (u := a 5) (v := a 6) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
        (step h 3) (step h 4) (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
    have r := tiny hc n e.2 (by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega)
    rw [r] at t
    have lt : d a 6 < a 4 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    rw [Nat.mod_eq_of_lt lt] at s
    (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
  · (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
def Linear (a : Nat → Nat) (c n : Nat) : Prop :=
  a n + a (n-3) = a (n-2) + c + a (n-1)

theorem finishStep (h : Rec a c) (i : Nat)
    (bound : d a (i+4) < a (i+2)) : Linear a c (i+5) := by
  have t := step h i
  rw [Nat.mod_eq_of_lt bound] at t
  have u := splitD h i
  have v := splitD h (i+1)
  change a (i+5) + a (i+2) = a (i+3) + c + a (i+4)
  (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega

theorem stabilization (h : Rec a c) (n : Nat)
    (hn : (if c ≤ 2 then 9 else 11) ≤ n) : Linear a c n := by
  split at hn
  · rename_i hsmall
    have casesN : n = 9 ∨ n = 10 ∨ 11 ≤ n := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    rcases casesN with rfl | rfl | hbig
    · exact finishStep h 4 (nine h hsmall)
    · exact finishStep h 5 (ten h hsmall)
    · have eq : n = n-11+11 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
      rw [eq]
      exact finishStep h (n-11+6) (late h (n-11))
  · have eq : n = n-11+11 := by (try simp only [Nat.add_assoc, Nat.reduceAdd] at *) <;> omega
    rw [eq]
    exact finishStep h (n-11+6) (late h (n-11))

def witness (z c : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => z
  | n+4 => witness z c (n+2) + (c + witness z c (n+3) % witness z c (n+1))

theorem witness_rec (z : Nat) (hz : 0 < z) (hc : 0 < c) : Rec (witness z c) c := by
  constructor
  · intro n
    match n with
    | 0 => simp [witness]
    | 1 => simp [witness]
    | 2 => simpa [witness] using hz
    | i+3 =>
      rw [witness]
      omega
  · intro i
    rw [witness]

theorem sharp_large (h : Rec a c) (hc : 3 ≤ c)
    (x : a 1 = 1) (y : a 2 = 1) (z : a 3 = c-1) : ¬ Linear a c 10 := by
  have b := h.2 0
  have e := h.2 1
  have f := h.2 2
  have g := h.2 3
  have i := h.2 4
  have j := h.2 5
  have k := h.2 6
  simp only [Nat.reduceAdd, x,y,z,Nat.mod_one] at b e f g i j k
  have mod6 : a 5 % (c-1) = 1 := by
    rw [Nat.mod_eq_sub_mod (show c-1 ≤ a 5 by omega)]
    rw [Nat.mod_eq_sub_mod (show c-1 ≤ a 5 - (c-1) by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [mod6] at f
  have mod7 : a 6 % a 4 = 0 := by
    rw [Nat.mod_eq_sub_mod (show a 4 ≤ a 6 by omega)]
    rw [show a 6 - a 4 = a 4 by omega, Nat.mod_self]
  rw [mod7] at g
  have mod8 : a 7 % a 5 = c := by
    rw [Nat.mod_eq_sub_mod (show a 5 ≤ a 7 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [mod8] at i
  have mod9 : a 8 % a 6 = 2*c := by
    rw [Nat.mod_eq_sub_mod (show a 6 ≤ a 8 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [mod9] at j
  have v := Nat.mod_lt (a 9) (show 0 < a 7 by omega)
  change ¬ (a 10 + a 7 = a 8 + c + a 9)
  omega

theorem sharp (hc : 0 < c) :
    ∃ a : Nat → Nat, Rec a c ∧ ¬ Linear a c (if c ≤ 2 then 8 else 10) := by
  by_cases t : c ≤ 2
  · rw [if_pos t]
    refine ⟨witness 1 c, witness_rec 1 (by decide) hc, ?_⟩
    have e : c = 1 ∨ c = 2 := by omega
    rcases e with rfl | rfl <;> unfold Linear <;> decide
  · rw [if_neg t]
    have h := witness_rec (c-1) (by omega) hc
    exact ⟨_, h, sharp_large h (by omega) (by simp [witness]) (by simp [witness]) (by simp [witness])⟩

#print axioms stabilization
#print axioms sharp
end Stabilization
