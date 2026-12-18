import Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPNeeded

/-! # Both MP arguments are earlier than the current proof line

Open the numeral predecessor and the witnesses of the two nested
pairs in the parent's shape. The inner left input has the predecessor
as a member by the two equalities with the tag and the numeral.
Hence the payload is strictly below the inner pair and below the
line. Each argument is weakly bounded by that payload.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf pad get extra ap)
open DecoderArithmetic
open Values (bind carry num room fit)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
variable {n d : Nat} {Γ : List (HF.Formula n)} {x y : Fin n}

private theorem twoSteps {p : HF.Formula (n+2)} (h : Pf Γ (ex (ex p)) 48)
    (b : depth p ≤ 900)
    (a : Pf (Unpair.twoOpen Γ p) (.mem x.succ.succ y.succ.succ) d) :
    Pf Γ (.mem x y) (max 48 (max 0 d+48)+48) := by
  have g : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have u := g.exE (q:=.mem x.succ y.succ) a
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  exact h.exE (p:=ex p) (q:=.mem x y) u
    (room (by rw [depth_ex,depth_ex]; omega)) (of_decide_eq_true rfl)

private def pred28 : HF.Formula 18 := andF (numeralF 0 27) (successor 0 4)
private def pairIn : HF.Formula 23 := andF (.eq 1 11) (andF (.eq 0 10) (pairF 1 0 2))
private def pairOut : HF.Formula 21 := andF (.eq 1 10) (andF (ex (ex pairIn)) (pairF 1 0 2))
private def pairTop : HF.Formula 19 := andF (.eq 0 13) (ex (ex pairOut))
private abbrev pre := pred28 :: base.map (rename Fin.succ)
private abbrev topRow := pairTop :: pre.map (rename Fin.succ)
private abbrev mid := Unpair.twoOpen topRow pairOut
private abbrev last := Unpair.twoOpen mid pairIn

private theorem inner : Pf last (.mem 10 17) (2^225+600) := by
  have i := bind base pred28
  have j := bind pre pairTop
  have k := Unpair.underTwo topRow pairOut
  have l := Unpair.underTwo mid pairIn
  have z := Force.comp k l
  have u := Force.comp j z
  have t := Force.comp i u
  have F := arithmetic.1.map t
  have E := F.data.basis.env
  have nt : Pf base (number 11) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have tag : Pf base (.eq 5 3) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))
  have tag' : Pf last (.eq 11 9) 0 := carry t tag
  have s : Pf pre pred28 0 := get List.mem_cons_self
  have su : Pf last (successor 5 9) 24 :=
    Values.succMap u (s.right (by change price pred28 ≤ AddSeed.K;decide +kernel))
  have v := AddAdvance.selfMember E (pad su (by decide))
  have a : Pf topRow pairTop 0 := get List.mem_cons_self
  have e : Pf last (.eq 4 17) 24 :=
    carry z (a.left (by change price pairTop ≤ AddSeed.K;decide +kernel))
  have b : Pf mid pairOut 0 := get List.mem_cons_self
  have h : Pf last (pairF 3 2 4) 48 := by
    have c := (b.right (by change price pairOut ≤ AddSeed.K;decide +kernel)).right (by decide +kernel)
    have w := carry l c
    rw [Line.rename_pair] at w
    exact w
  have c : Pf last pairIn 0 := get List.mem_cons_self
  have r : price pairIn ≤ AddSeed.K := by decide +kernel
  have r' : price (andF (HF.Formula.eq (0 : Fin 23) 10) (pairF 1 0 2)) ≤ AddSeed.K := by decide +kernel
  have g := E.trans (c.left r) tag'
  have w := ap (E.mem (E.refl 5) (E.symm g)) v
  let p := HF.Formula.mem (5 : Fin 23) 1
  have a' : Pf last (number 17) 0 := num t nt
  have d := Strict.fromGraphs (x:=1) (i:=5) (F.map (Force.addContext last p)) (extra p a')
    (extra p e) (extra p ((c.right r).left r')) (get List.mem_cons_self)
    (extra p ((c.right r).right r')) (extra p h)
  exact pad (d.inlineProof w) (by decide)

private theorem outer : Pf topRow (.mem 6 13) (2^225+792) := by
  have a : Pf topRow pairTop 0 := get List.mem_cons_self
  have b : Pf mid pairOut 0 := get List.mem_cons_self
  have x : Pf topRow (ex (ex pairOut)) 48 :=
    pad (a.right (by change price pairTop ≤ AddSeed.K; decide +kernel)) (by decide)
  have y : Pf mid (ex (ex pairIn)) 48 :=
    (b.right (by change price pairOut ≤ AddSeed.K; decide +kernel)).left (by decide +kernel)
  have w := twoSteps (x:=(8 : Fin 21)) (y:=15) y (by decide +kernel) inner
  exact twoSteps (x:=6) (y:=13) x (by decide +kernel) w

theorem payload : Pf base (.mem 4 11) (2^226) := by
  have s : Pf base (Recognize.shape 11 6 5 4) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ List.mem_cons_self)))))))))
  have t : Pf pre (ex pairTop) 0 := by
    have g := carry (bind base pred28) s
    rw [Rejection.renameShape] at g
    exact g
  have h : Pf base (numeralF 3 28) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ List.mem_cons_self))))))))))
  rw [numeralF] at h
  have a : Pf (pairTop :: pre.map (rename Fin.succ)) (rename Fin.succ (HF.Formula.mem 5 12)) (2^225+792) := by
    rw [rename]
    exact outer
  have v := t.exE (p:=pairTop) (q:=.mem 5 12) (e:=2^225+792) a
    (by decide +kernel) (of_decide_eq_true rfl)
  exact pad (h.exE (p:=pred28) (q:=.mem 4 11) v
    (by decide +kernel) (of_decide_eq_true rfl)) (by decide)

theorem smaller : Smaller := by
  intro y hy
  have k := into base 4
  have F := arithmetic.1.map k
  have r : Pf one (components 1 0 6) 0 := get List.mem_cons_self
  have b : price (components (1 : Fin 19) 0 6) ≤ AddSeed.K := by decide +kernel
  have t : price (andF (number (0 : Fin 19)) (pairF 1 0 6)) ≤ AddSeed.K := by decide +kernel
  have a := Commutative.pair (x:=1) (y:=0) (z:=6) F (pad ((r.right b).left t) (by decide))
    ((r.right b).right t)
  have nv : Pf base (number 4) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have nt : Pf base (number 11) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have l : Pf one (Unpair.before y 6) (2^223) := by
    rcases hy with rfl|rfl
    · exact a.1
    exact a.2
  have u : Pf one (.mem 6 13) (2^226) := carry k payload
  exact (Strict.weakStrict F (num k nv) (num k nt) l u).enlarge (by decide) (by decide)

theorem fromPath (X : Extend) (R : Report) : Needed := needed smaller X R

theorem fromChecks (X : Extend) (R : Report) (T : Tags) :
    Children.D branch (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  mpFromArithmetic smaller X R T

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end

