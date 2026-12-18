import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialPositive

/-! # A marked row modulus cannot divide one

At index i the modulus D succeeds M·(i+1). Its predecessor is
nonempty. A nonzero quotient giving one would force that predecessor
to lie in one, and a zero quotient gives the empty output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open MP.Witness.Reach.Pure (Mod divOpen)
variable {D r : Fin n}

private theorem bounded (A : Base Γ) (ni : Pf Γ (number i) 512)
    (s : Pf Γ (successor i j) 24) (w : Pf Γ (prodF M j v) 0)
    (p : Pf Γ (.mem x M) d) : Pf Γ (.mem x v) (d + (2^220 + 2^227)) := by
  let P := HF.Formula.mem x M
  let R := prodF j M v
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) R)
  have g := positive (z:=x) (M:=M) (v:=v) (A.map e)
    (extra R (extra P ni)) (extra R (extra P s)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))
  exact (g.inlineProof (extra P (A.facts.mulAt (pad w (by decide))))).inlineProof p

private theorem noMember (e : Pf Γ (empty y) 24) (h : Pf Γ (.mem x y) d) :
    Pf Γ .bot (max 26 d + 1) := by
  have no : Pf Γ ((HF.Formula.mem x y).imp .bot) 26 :=
    (e.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap no h

private theorem oneCase (A : Base Γ) (e : Pf Γ (empty y) 24)
    (t : Pf Γ (successor y v) 0) (xz : Pf Γ (.mem x z) d) (zv : Pf Γ (.mem z v) 0) :
    Pf Γ .bot (d + 1024) := by
  have lr := ap (AddAdvance.successorTest (pad t (by decide)) z).1 zv
  let P := HF.Formula.mem z y
  let Q := HF.Formula.eq z y
  have E := A.facts.data.basis.env.push Q
  have h : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have w := ap (E.mem (E.refl x) h) (extra Q xz)
  exact pad (Unpair.splitAt lr
    (noMember (x:=z) (extra P e) (get (d:=0) List.mem_cons_self))
    (noMember (extra Q e) w) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem noZero (A : Base Γ) (t : Pf Γ (successor y v) 0)
    (h : Pf Γ (prodF D r v) 0) (er : Pf Γ (empty r) 24) :
    Pf Γ .bot 19000 := by
  have E := A.facts.data.basis.env
  have eq := MP.Ring.emptyOutput A.facts er h
  have yv := AddAdvance.selfMember E (pad t (by decide))
  have t := ap (E.mem (E.refl y) (E.symm eq)) yv
  exact pad (noMember er t) (by decide)

private theorem noProduct (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (.mem x M) 0) (e : Pf Γ (empty y) 24) (t : Pf Γ (successor y v) 0)
    (nr : Pf Γ (number r) 0) (h : Pf Γ (prodF D r v) 0) : Pf Γ .bot (2^229) := by
  let F := A.facts
  have lr := Commutative.decompose F.data F.compare F.left F.addInd F.ind (pad nr (by decide))
  have a := noZero (A.map (Force.addContext Γ (empty r))) (extra _ t) (extra _ h)
    (get List.mem_cons_self)
  let P := Commutative.pred r
  let R := andF (number 0) (successor 0 r.succ)
  let Δ := R :: (P::Γ).map (rename Fin.succ)
  have u := Force.comp (Force.addContext Γ P) (bind _ R)
  have v₀ : Pf Δ R 0 := get List.mem_cons_self
  have zD := AddAdvance.selfMember F.data.basis.env (pad m.last (by decide))
  have xz := bounded A m.ni (pad m.first (by decide)) m.product p
  have zv := bounded (i:=0) (j:=r.succ) (A.map u)
    (pad (v₀.left (of_decide_eq_true rfl)) (by decide))
    (v₀.right (of_decide_eq_true rfl)) (Unpair.prodMap u h) (carry u zD)
  let Z := HF.Formula.mem z.succ v.succ
  have b := oneCase (y:=y.succ) (z:=z.succ) (x:=x.succ) (v:=v.succ) (A.map (Force.comp u (Force.addContext Δ Z)))
    (extra Z (carry u e)) (extra Z (Values.succMap u t)) (extra Z (carry u xz))
    (get List.mem_cons_self)
  have hp : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have c := hp.exE (p:=R) (q:=.bot) (b.inlineProof zv)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (Unpair.splitAt lr a c (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem notOne (A : Base Γ) (m : Mod Γ M i s z D)
    (_nv : Pf Γ (number v) 512) (p : Pf Γ (.mem x M) 0)
    (e : Pf Γ (empty y) 24) (t : Pf Γ (successor y v) 0)
    (bad : Pf Γ (Div D v) 0) : Pf Γ .bot (2^230) := by
  refine pad (divOpen (q:=.bot) (e:=2^229) bad (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ f j r nr h
  exact noProduct (A.map j) (m.map j) (carry j p) (carry j e) (Values.succMap j t) nr h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
