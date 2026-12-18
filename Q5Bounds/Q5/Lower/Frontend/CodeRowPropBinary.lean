import Q5Bounds.Q5.Lower.Frontend.CodeRowSigns

/-! # Signed binary connectives in the set-theoretic deduction

The two child signs suffice to prove the sign computed by the decoder.
Unrecognised opcodes denote falsity, as in Tree.binary.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open GraphKit (depth depth_and)
open Children (D cap)

variable {n : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

def combine (op : Nat) (p q : HF.Formula n) : HF.Formula n :=
  match op with
  | 5 => andF p q
  | 6 => orF p q
  | 7 => p.imp q
  | 8 => andF (p.imp q) (q.imp p)
  | _ => .bot

theorem combineDepth (op : Nat) (hp : depth p ≤ 800) (hq : depth q ≤ 800) :
    depth (combine op p q) ≤ 810 := by
  unfold combine
  split
  · rw [depth_and]; omega
  · change depth ((p.imp .bot).imp q) ≤ 810
    simp only [depth]; omega
  · rw [depth]; omega
  · simp only [depth_and,depth]; omega
  · exact of_decide_eq_true rfl

private theorem head (p : HF.Formula n) (Γ : List (HF.Formula n)) : D (p :: Γ) p 0 :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl

private theorem push {d : Nat} (p : HF.Formula n) (x : D Γ q d) : D (p :: Γ) q d :=
  x.weaken fun _ h => .tail _ h

private theorem andSigned {d : Nat} (a b : Bool) (hp : depth p ≤ 802) (hq : depth q ≤ 802)
    (x : D Γ (signed a p) d) (y : D Γ (signed b q) d) :
    D Γ (signed (a && b) (andF p q)) (d+32) := by
  have pos : price (andF p q) ≤ cap := by rw [price,depth_and,cap]; omega
  have neg : price ((andF p q).imp .bot) ≤ cap := by
    simp only [price,depth,depth_and,cap]; omega
  have h := head (andF p q) Γ
  cases a
  · change D Γ (p.imp .bot) d at x
    exact ((push _ x).mp (h.left pos)).impI.enlarge
      (max_le (max_le le_rfl le_rfl) neg) (by omega)
  cases b
  · change D Γ (q.imp .bot) d at y
    exact ((push _ y).mp (h.right pos)).impI.enlarge
      (max_le (max_le le_rfl le_rfl) neg) (by omega)
  exact (Deriv.andI x y pos).enlarge le_rfl (by omega)

private theorem impSigned {d : Nat} (a b : Bool) (hp : depth p ≤ 802) (hq : depth q ≤ 802)
    (x : D Γ (signed a p) d) (y : D Γ (signed b q) d) :
    D Γ (signed (!a || b) (p.imp q)) (d+16) := by
  cases a
  · change D Γ (p.imp .bot) d at x
    have bad := (push p x).mp (head p Γ)
    have z := bad.weaken (Θ:=q.imp .bot :: p :: Γ) fun _ h => .tail _ h
    apply z.impI.classical.impI.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  cases b
  · change D Γ (q.imp .bot) d at y
    have bad := (push (p.imp q) y).mp ((head (p.imp q) Γ).mp (push (p.imp q) x))
    apply bad.impI.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  apply (push p y).impI.enlarge
  · change max cap (price (p.imp q)) ≤ cap
    simp only [price,depth,cap]; omega
  · omega

private theorem negSigned (a : Bool) (hp : depth p ≤ 800) (x : D Γ (signed a p) 0) :
    D Γ (signed (!a) (p.imp .bot)) 4 := by
  cases a
  · exact x.enlarge le_rfl (by decide)
  apply ((head (p.imp .bot) Γ).mp (push (p.imp .bot) x)).impI.enlarge
  · simp only [price,depth,cap]; omega
  · decide

theorem binarySigned (op : Nat) (a b : Bool) {p q : HF.Formula n}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) :
    D (signed b q :: signed a p :: Γ) (signed (Tree.binary op a b) (combine op p q)) 100 := by
  have x := push (signed b q) (head (signed a p) Γ)
  have y := head (signed b q) (signed a p :: Γ)
  have lo : depth p ≤ 802 := by omega
  have hi : depth q ≤ 802 := by omega
  unfold combine
  split
  · exact (andSigned a b lo hi x y).enlarge le_rfl (by decide)
  · have neg := negSigned a hp x
    have h := impSigned (!a) b (p:=p.imp .bot) (by simp only [depth]; omega) hi neg
      (y.enlarge le_rfl (show 0 ≤ 4 by decide))
    rw [Bool.not_not] at h
    exact h.enlarge le_rfl (by decide)
  · exact (impSigned a b lo hi x y).enlarge le_rfl (by decide)
  · have h := andSigned (!a || b) (!b || a) (p:=p.imp q) (q:=q.imp p)
      (by rw [depth]; omega) (by rw [depth]; omega)
      (impSigned a b lo hi x y) (impSigned b a hi lo y x)
    have truth : ((!a || b) && (!b || a)) = (a == b) := by cases a <;> cases b <;> rfl
    rw [truth] at h
    exact h.enlarge le_rfl (by decide)
  · have fallback : Tree.binary op a b = false := by
      unfold Tree.binary
      split <;> first | contradiction | rfl
    rw [fallback]
    exact (head .bot _).impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
