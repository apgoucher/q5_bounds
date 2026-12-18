import Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds
import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRestrict

/-! # Restricting an order edge at a regular stage, including a nondiagonal right side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing
open GraphKit.Orders (cutF dep_cut regularF dep_relation relationF stepF dep_con coordinateF)
open Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Order.Compose.one from Q5Bounds.Q5.Lower.Frontend.CodeComposeFire
open private Joint.lowBound from Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds
variable {y t g a s r i u : Fin n}

/-- At an earlier coordinate every firing in the original condition also
occurs in the restriction, since the firing row already lies in the level. -/
private theorem toSlice (h : PinBuild.RegularSlice Γ x t a c)
    (rx : Hit Γ (raw x) 72) (g r : Fin n) : Joint.Sends Γ g c r x a (2^157) := by
  have u : Joint.Sends Γ g c r x a (max (2^156+100) 24+96) := by
    apply Joint.sendByRows
    intro m Δ σ j i y w b hw row tr
    have k := h.map j
    let P := regularF (σ t)
    let Q := ex (level (σ t).succ 0)
    have l := Joint.lowBound ((k.toGround.push Q).push P)
      (get (u:=P) List.mem_cons_self)
      (t:=σ c) (i:=i) (u:=y) (b:=b)
      (lev:=⟨get (u:=Q) (.tail _ List.mem_cons_self), k.lev.size⟩)
      (((rx.shiftRaw j).under Q).under P)
      (extra P (extra Q k.mem)) (extra P (extra Q hw)) (extra P (extra Q row))
    have low := (l.inlineProof (extra Q k.reg)).inlineProof k.lev.pf
    exact pad (Joint.makeFire (k.cut.put (pad hw (by decide)) low) row tr) (by decide)
  intro m Δ σ j i y fi
  exact pad (u j i y fi) (by decide)

private theorem includeBoth (k : Joint.Sends Γ g c r x a (2^157))
    (v : Hit Γ (cutF y t b) 24)
    (l : Hit Γ ((fires g y c r i u).imp (fires g x c r i u)) (2^100+1500)) :
    Goal Γ ((fires g b c r i u).imp (fires g a c r i u)) (2^157+5) := by
  let P := fires g b c r i u
  have j := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=u)
    (v.under P) (get List.mem_cons_self)
  exact (done (Joint.Sends.applyAt (k.map (Joint.push Γ P)) ((l.under P).ap j).pf)).imp

theorem sendConsistency (h : PinBuild.RegularSlice Γ x t a c)
    (rx : Hit Γ (raw x) 72) (v : Hit Γ (cutF y t b) 24)
    (l : Pf Γ (consistentF g x y c r) (2^100+1472)) :
    Pf Γ (consistentF g a b c r) (2^157+37) := by
  have j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have k := (Hit.mk l (Order.Compose.small (dep_con ..))).fresh.fresh
  have p := Order.Compose.one (h.cut.shiftCut j) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) k.left
  have q := includeBoth (Joint.Sends.map (toSlice h rx g r) j) (v.shiftCut j) (i:=1) (u:=0) k.right
  exact (p.leftRight q).all.all (Order.Compose.small (dep_con ..))

open PinBuild
private theorem evaluate (k : Pf Γ (stepF g s x y) 0)
    (i : Pf Γ (.mem c s) 566) (v : Pf Γ (coordinateF c) 0)
    (u : Pf Γ (Order.Compose.test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x y c r) (2^100+1472) := by
  have z := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at z
  have h := ((z.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap u).pf (by omega)

theorem orderedStep (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Pf Γ (stepF g s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Hit Γ (cutF x t a) 24) (r : Hit Γ (cutF y t b) 24) :
    Pf Γ (stepF g t a b) (2^157+123) := by
  have lev := levelExists (unpack v).left.pf lt
  have rx := (unpack v).right.right.left
  have left := fromLower k (ordinal reg) lev (cutBound reg (rx.pad (by decide)) l)
  have right := fromLower k (ordinal reg) lev (cutBound reg ry r)
  refine Order.Compose.build (g:=g) (s:=t) (x:=a) (y:=b) (d:=2^157+37)
    (pad left (by decide)) (pad right (by decide)) (pad (rawCut l rx) (by decide)) ?_
  intro m Δ σ j c p mem cc test
  have reg' := carry j reg
  rw [renReg] at reg'
  have h : RegularSlice Δ (σ x) (σ t) (σ a) c :=
    ⟨k.map j,reg',lev.shiftExists j,l.shiftCut j,mem⟩
  have ord := carry j (ordinal big)
  rw [renOrd] at ord
  have old := Order.Compose.trans ord (t:=σ t) (carry j lt) mem
  exact sendConsistency h (rx.shiftRaw j) (r.shiftCut j)
    (evaluate (stepCarry j v) old cc (h.trigger test))

private theorem orderedRecord (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Hit Γ (Order.record g s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Hit Γ (cutF x t a) 24) (r : Hit Γ (cutF y t b) 24) :
    Goal Γ (relationF t a b) (2^157+183) := by
  let p := stepF g s x y
  have j := orderedStep (g:=g) (x:=x) (k.push p) (extra p reg) (extra p big) (extra p lt)
    (get (u:=p) List.mem_cons_self) (ry.under p) (l.under p) (r.under p)
  have w := j.inlineProof v.right.pf
  have h := historyCut big lt v.left.pf
  apply Goal.witness (d:=2^157+171) (P:=Order.record 0 t.succ a.succ b.succ) g
  rw [renameRecord]
  exact (done h).leftRight (done w)

theorem cutOrder (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 0)
    (v : Pf Γ (relationF s x y) 0) (ry : Hit Γ (raw y) 203)
    (l : Pf Γ (cutF x t a) 0) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (relationF t a b) (2^157+231) := by
  let P := Order.record 0 s.succ x.succ y.succ
  have z : Hit Γ (ex P) 0 := ⟨v,Order.Compose.small (dep_relation s x y)⟩
  have reg' := carry (added P Γ) reg
  have big' := carry (added P Γ) big
  rw [renReg] at reg' big'
  have left : Hit Γ (cutF x t a) 24 := ⟨pad l (by decide),Order.Compose.small (dep_cut ..)⟩
  have right : Hit Γ (cutF y t b) 24 := ⟨pad r (by decide),Order.Compose.small (dep_cut ..)⟩
  refine z.elim (p:=relationF t a b) (e:=2^157+183) ?_ (Order.Compose.small (dep_relation t a b))
  rw [renameRelation]
  exact orderedRecord (k.next P) reg' big' (carry (added P Γ) lt) z.opened
    (ry.shiftRaw (added P Γ)) (left.shiftCut (added P Γ)) (right.shiftCut (added P Γ))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
