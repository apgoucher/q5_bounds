import Q5Bounds.Q5.Lower.Frontend.ForcingJointCut

/-! # A fixed early target in two stages of the same history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Q5Bounds.Choice.SetForcing
open Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private lowBound from Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds

theorem crossBounds (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0) :
    Bounds Γ x y a := by
  have inY := (unpack lo).left.pf
  have lv := Decide.NameChild.existsLevel inY
  constructor
  · intro m Δ f j w t i u v lt mem row
    have a₀ := carry j reg
    rw [renReg] at a₀
    exact lowBound (k.map j) a₀ (lv.shiftExists j) (unpack (stepCarry j hi)).right.right.left
      lt mem row
  · intro m Δ f j w t i u v coord mem row
    have a₀ := carry j reg
    rw [renReg] at a₀
    exact rev j t (ordOfReg (regularAt coord)) (rowStage (k.map j) (ordOfReg a₀)
      (Rank.carryIn j inY) mem row)

private theorem sendCons (own : Pf Γ (consistentF g x x t r) 80)
    (h : Sends Γ g t r y x (H+4)) : Pf Γ (consistentF g x y t r) (H+38) := by
  let P := fires g.succ.succ y.succ.succ t.succ.succ r.succ.succ 1 0
  have k := (Hit.mk own (small (dep_con ..))).fresh.fresh
  have j := comp (comp (up Γ) (up _)) (push _ P)
  have z := h j 1 0 (get List.mem_cons_self)
  exact ((done k.left.pf).leftRight (done z).imp).all.all (small (dep_con ..))

private theorem restrictCons (k : Ground Γ) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (hi : Pf Γ (stepF g b x y) 0) (low : Pf Γ (stepF g a c c) 0)
    (lim : Bounds Γ x c a) (cut : Hit Γ (cutF x a c) 24)
    (l : Pf Γ (.mem t a) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g c t r) 0) :
    Pf Γ (consistentF g c y t r) (H+38) := by
  have lv := Decide.NameChild.existsLevel (unpack low).left.pf
  have sl : PinBuild.RegularSlice Γ x a c t :=
    ⟨k,pad reg (by decide),lv.pad (by decide),cut,l⟩
  have p := sl.trigger act
  have u := trans (ordOfReg big) lt l
  let P := HF.Formula.mem t b
  have z := evalAt (extra P hi) (t:=t) (get List.mem_cons_self) (extra P v) (extra P p)
  have top := z.inlineProof u
  have bot := evalAt low l v act
  have back : Sends Γ g t r x c H := lim.back cut l (pad bot (by decide))
  apply sendCons bot
  intro m Δ f j i u e
  have a₀ := carry j top
  rw [renCons] at a₀
  have b₀ : Sends Δ (f g) (f t) (f r) (f x) (f c) H := back.map j
  exact pad (b₀.applyAt (retain a₀ e)) (by decide)

/-- Restriction of a high comparison retains all fired rows at each early test. -/
theorem stepDown (k : Ground Γ) (rev : Reverse Γ a) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (diag : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g a c c) 0)
    (early : Pf Γ (stepF g a y y) 0) (cut : Hit Γ (cutF x a c) 24)
    (hi : Pf Γ (stepF g b x y) 0) : Pf Γ (stepF g a c y) (H+124) := by
  have lim := crossBounds k rev reg diag low
  refine build (d:=H+38) (pad (unpack low).left.pf (by decide))
    (pad (unpack early).left.pf (by decide))
    (pad (unpack low).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r l v act
  have s := carry j reg
  have h := carry j big
  rw [renReg] at s h
  exact restrictCons (k.map j) s h (carry j lt) (stepCarry j hi) (stepCarry j low)
    (lim.map j) (cut.shiftCut j) l v act

private theorem raiseCons (k : Ground Γ) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g a c y) 0)
    (lim : Bounds Γ x y a) (cut : Hit Γ (cutF x a c) 24)
    (l : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g x t r) 0) :
    Pf Γ (consistentF g x y t r) (H+38) := by
  have inc : Pf Γ (sub c x) 256 :=
    pad ((done cut.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have u := trigger k hist (unpack hi).left.pf l v (unpack low).right.right.left inc act
  apply sendCons (evalAt hi l v act)
  intro m Δ f j i z e
  have v' := carry j v
  rw [renCoord] at v'
  have h := (lim.map j).stage v' e
  let P := HF.Formula.mem (f t) (f a)
  have u' := carry j u
  rw [renTest] at u'
  have m := evalAt (extra P (stepCarry j low)) (t:=f t) (get List.mem_cons_self)
    (extra P v') (extra P u')
  have b₀ := fireOfSub (x:=f c) (y:=f x) (extra P (carry j inc)) (retain m (extra P e))
  have sz := dep_fire (f g) (f x) (f t) (f r) i z
  apply (h.cut b₀).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem highLevel (k : Ground Γ) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (early : Pf Γ (stepF g a y y) 0) : Pf Γ (inLevelF y b) H :=
  pad (mono k (ordOfReg big) (Decide.NameChild.existsLevel (unpack hi).left.pf)
    lt (unpack early).left.pf) (by decide)

/-- A firing of the early target already places the tested coordinate below a. -/
theorem stepUp (k : Ground Γ) (rev : Reverse Γ a) (reg : Pf Γ (regularF a) 24)
    (big : Pf Γ (regularF b) 24) (lt : Pf Γ (.mem a b) 0)
    (hist : Pf Γ (history g b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (early : Pf Γ (stepF g a y y) 0) (cut : Hit Γ (cutF x a c) 24)
    (lo : Pf Γ (stepF g a c y) 0) : Pf Γ (stepF g b x y) (H+124) := by
  have lim := crossBounds k rev reg hi early
  have upY := highLevel k big lt hi early
  refine build (d:=H+38) (pad (unpack hi).left.pf (by decide)) (pad upY (by decide))
    (pad (unpack hi).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r l v act
  have h := carry j hist
  rw [renameHistory] at h
  exact raiseCons (k.map j) h (stepCarry j hi) (stepCarry j lo)
    (lim.map j) (cut.shiftCut j) l v act

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
