import Q5Bounds.Q5.Lower.Frontend.CodeDecoderReach

/-! # Certifying the one-point path

The antecedent for a successor and uniqueness of the marked point
give the compiled comparison of zero with itself. Elimination opens
its pair of witnesses. Even in a nonstandard model, the upper witness
has no members. The resulting contradiction gives the required step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

private theorem fourthDepth {a b c d e : HF.Formula 4}
    (h : depth (andF a (andF b (andF c (andF d e)))) ≤ 2000) :
    depth d ≤ 2000 := by
  rw [depth_and,depth_and,depth_and,depth_and] at h
  omega

private theorem peelDepth (u : HF.Formula 1) (r : HF.Formula 4)
    (c : depth u ≤ 2000)
    (e : HF.Formula.all (.imp (number 0) u) =
      HF.Formula.all (.imp (number 0) (guard (guard (guard r))))) :
    depth r ≤ 2048 := by
  have h : depth (HF.Formula.all (.imp (number 0) u)) ≤ 2048 := by
    have a : depth (number (0 : Fin 1)) ≤ 20 := by decide +kernel
    rw [depth,depth]
    omega
  rw [e,depth,depth] at h
  simp only [guard,depth_ex,depth_and] at h
  omega

theorem rowSize : depth row ≤ 2048 := by
  have b : depth (pairAt reach (0 : Fin 4) 0) ≤ 2000 := fourthDepth Prepared.parsedSize
  have c := depth_rename (fun _ => (0 : Fin 1)) (pairAt reach (0 : Fin 4) 0)
  rw [Children.renamePairAt] at c
  exact peelDepth (pairAt reach (0 : Fin 1) 0) row (c.le.trans b) exactReach

theorem stepSize : depth step ≤ 2048 := by
  have h := rowSize
  rw [row,depth_and,depth_and,depth_and] at h
  omega

theorem uniqueSize : depth unique ≤ 2060 := by
  have h := stepSize
  rw [step,depth,depth,depth,point,depth_and] at h
  rw [unique,depth,depth,depth,depth,depth]
  omega

theorem outputSize : depth (output (3 : Fin 4) 1 0) ≤ 2060 := by
  have h := rowSize
  rw [row,depth_and,depth_and,point,depth_and,divides,depth_ex] at h
  have b : depth (numeralF (0 : Fin 5) 1) ≤ 100 := by decide +kernel
  rw [output,depth_ex,depth_and]
  omega

private theorem impossible {Ξ : List (HF.Formula 5)} (h : D Ξ zeroLt 256) :
    D Ξ .bot 384 := by
  let w : HF.Formula 7 := andF (empty 1) (andF (empty 0) (.mem 1 0))
  let Δ := w :: Ξ.map (rename (Prepared.shiftSlots 5 2))
  have a : D Δ w 0 := ax List.mem_cons_self
  have b := a.right (of_decide_eq_true rfl)
  have no : D Δ (.imp (.mem 1 0) .bot) 50 :=
    ((b.left (by decide +kernel)).allE 1).enlarge (by decide) le_rfl
  have bad := ap no (b.right (by decide +kernel))
  have t : D Ξ (Prepared.telescope 5 2 w) 256 := by
    unfold zeroLt at h
    rw [Formula.compile,Term.compile,Term.compile,numeralF,numeralF] at h
    exact h
  exact pad (Prepared.openBlock (n:=5) (v:=.bot) (u:=w) (m:=2) t bad (by decide +kernel)
    (by decide)) (by decide)

private theorem contradictory {Θ : List (HF.Formula 5)}
    (r : D Θ (.eq 0 0) 165) (eq : D Θ (.eq 0 4) 165) :
    D (same.imp zeroLt :: Θ) .bot 384 := by
  have x : Trace Θ id cap 165 (.var 0) 0 := .var 0 r
  have y : Trace Θ id cap 165 (.var 4) 0 := .var 4 eq
  have test : D Θ same 201 := x.equal y (by decide +kernel)
  have f : D (same.imp zeroLt :: Θ) (same.imp zeroLt) 0 := ax List.mem_cons_self
  exact impossible (pad (ap f (push _ test)) (by decide))

private theorem conclude {Ξ : List (HF.Formula 4)}
    {a b c h v : HF.Formula 5}
    (u : D Ξ (.all (.imp a (.imp b (.imp c (.eq 0 4))))) 160)
    (refl : D Ξ (.all (.eq 0 0)) 0)
    (us : depth (.all (.imp a (.imp b (.imp c (.eq 0 4))))) ≤ 2060)
    (sm : depth (.all (.imp a (.imp (andF b c) (.imp h v)))) ≤ 2048)
    (bad : ∀ {Θ : List (HF.Formula 5)}, D Θ (.eq 0 0) 165 → D Θ (.eq 0 4) 165 →
      D (h :: Θ) .bot 384) :
    D Ξ (.all (.imp a (.imp (andF b c) (.imp h v)))) 416 := by
  let Δ := a :: Ξ.map (rename Fin.succ)
  let Θ := andF b c :: Δ
  have i : D Δ a 0 := ax List.mem_cons_self
  have j : D Θ (andF b c) 0 := ax List.mem_cons_self
  have g : D Δ (.imp a (.imp b (.imp c (.eq 0 4)))) 162 :=
    push _ (u.fresh.enlarge (max_le le_rfl (by unfold price cap; omega)) le_rfl)
  simp only [depth] at sm
  have room : price (andF b c) ≤ cap := by unfold price cap; omega
  have eq := ap (ap (push (andF b c) (ap g i)) (j.left room)) (j.right room)
  have r : D Θ (.eq 0 0) 165 :=
    push _ (push _ (refl.fresh.enlarge (by decide) (by decide)))
  have yes : D (h :: Θ) v 394 := by
    apply (push (v.imp .bot) (bad r eq)).impI.classical.enlarge _ le_rfl
    simp only [price,depth,cap]
    omega
  apply yes.impI.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,cap]
  omega

private theorem toStep {Ξ : List (HF.Formula 4)}
    (u : D Ξ unique 160) (refl : D Ξ (.all (.eq 0 0)) 0) : D Ξ step 416 :=
  conclude (a:=number 0) (b:=bound 0 3) (c:=divides 0 2 1)
    (h:=same.imp zeroLt) (v:=onward) u refl uniqueSize stepSize contradictory

private theorem dividesHere {Ξ : List (HF.Formula 4)}
    (h : D Ξ (output 3 1 0) 128) : D Ξ (divides 3 1 0) 176 := by
  let q : HF.Formula 5 := andF (numeralF 0 1) (factor 4 2 1)
  have a : D (q :: Ξ.map (rename Fin.succ)) q 0 := ax List.mem_cons_self
  have small : depth q ≤ 2060 := by
    have h := outputSize
    change depth (ex q) ≤ 2060 at h
    rw [depth_ex] at h
    omega
  have s : price q ≤ cap := by unfold price cap; omega
  have b : price (ex q)+64 ≤ cap := by rw [price,depth_ex]; unfold cap; omega
  have c : price (ex (factor (4 : Fin 5) 2 1))+64 ≤ cap := by
    rw [price,depth_ex]
    rw [show q = andF (numeralF 0 1) (factor 4 2 1) from rfl,depth_and] at small
    unfold cap
    omega
  exact h.exE ((a.right s).exFresh ((Nat.le_add_right ..).trans c)) b c

theorem room {k : Nat} (s : depth p ≤ k) (h : 24 + 4*k ≤ cap) :
    price p ≤ cap :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left 4 s) 24).trans h

theorem certificate {Ξ : List (HF.Formula 4)}
    (refl : D Ξ (.all (.eq 0 0)) 0)
    (c : D Ξ cancelAt 8)
    (r : D Ξ (number 3) 128) (l : D Ξ (number 2) 128)
    (m : D Ξ (number 1) 128) (d : D Ξ (number 0) 128)
    (a : D Ξ (bound 3 2) 128) (b : D Ξ (multiple 2 1) 128)
    (o : D Ξ (output 3 1 0) 128) : D Ξ row 512 := by
  have u := ap (ap (ap (ap (ap (ap (ap c r) l) m) d) a) b) o
  have s := toStep (pad u (by decide)) refl
  have p := (done a).and (done (dividesHere o))
  have block : Build Ξ row cap 488 := (done b).and (p.and (p.and (done s)))
  exact pad (block (room rowSize (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end
