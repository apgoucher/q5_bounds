import Q5Bounds.Q5.Lower.Frontend.ForcingJointRank

/-! # The ordinal rank bound needed for a joint refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private readRow from Q5Bounds.Q5.Lower.Frontend.CodeRowIndex
open private Decide.NameChild.first Decide.NameChild.existsLevel
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open Q5Bounds.Theory (ordinalFormula)
variable {L : Fin n}

/-- Only the direction from membership in the level to membership in the head
is used. The level law already supplies the other direction. -/
def Reverse (Γ : List (HF.Formula n)) (a : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (ordinalFormula t) 48 → Pf Δ (inLevelF t (f a)) (2^145) →
      Pf Δ (.mem t (f a)) (2^155)

theorem rowStage (k : Ground Γ) (o : Pf Γ (ordinalFormula a) 48)
    (inY : Pf Γ (inLevelF y a) 24) (mem : Pf Γ (.mem w y) 24)
    (row : Pf Γ (rowF w t i u b) 24) : Pf Γ (inLevelF t a) (2^145) := by
  have wh := Decide.NameChild.down k o inY mem
  apply pad (d:=2^130+120) _ (by decide)
  apply readRow (d:=2^130) ⟨row,of_decide_eq_true rfl⟩ (small (dep_in ..))
  intro m Δ f ext l r left outer
  let P := ordered l r (f w)
  have h := k.map ext
  have j := Force.carry ext o
  rw [renOrd] at j
  have v := Rank.carryIn ext wh
  have q := Decide.NameChild.first (y:=l) (z:=f w) (a:=r)
    (h.push P) (extra P j) (extra P v)
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have r₀ := Decide.NameChild.first (y:=f t) (a:=f i) h j (q.inlineProof outer)
    ⟨left,of_decide_eq_true rfl⟩
  rw [renIn]
  exact pad r₀ (by decide)

theorem limits (k : Decide.CheckRank.Frame Γ a L) (rev : Reverse Γ a)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0) :
    Bounds Γ x y a := by
  constructor
  · intro m Δ f j w t i u v lt mem row
    exact pad (earlyRow (k.map j) (unpack (stepCarry j hi)).right.right.left
      lt (j:=i) (y:=u) (b:=v) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i u v coord mem row
    have h := k.map j
    exact rev j t (ordOfReg (regularAt coord)) (rowStage h.ground (ordOfReg h.reg)
      (unpack (stepCarry j lo)).left.pf mem row)

structure Support (Γ : List (HF.Formula n)) (b x y z : Fin n) : Prop where
  left : Pf Γ (sub x z) 256
  right : Pf Γ (sub y z) 256
  split : Pf Γ (cover x y z) 256
  rawZ : Pf Γ (raw z) (2^180)
  rankZ : Pf Γ (inLevelF z b) (2^180)

private theorem lowBound (k : Ground Γ) (reg : Pf Γ (regularF a) 24)
    (lev : Hit Γ (ex (level a.succ 0)) 84) (h : Hit Γ (raw x) 72)
    (lt : Pf Γ (.mem t a) 0) (wm : Pf Γ (.mem w x) 24) (row : Pf Γ (rowF w t i u b) 24) :
    Pf Γ (inLevelF w a) (2^155) := by
  let P := level a.succ 0
  have j := added P Γ
  have r := Force.carry j reg
  rw [renReg] at r
  have fr : Decide.CheckRank.Frame (P :: Γ.map (rename Fin.succ)) a.succ 0 :=
    ⟨k.map j,r,get List.mem_cons_self⟩
  have row₀ := Force.carry j row
  rw [renRow] at row₀
  have s := earlyRow fr (h.shiftRaw j) (Force.carry j lt) (j:=i.succ) (y:=u.succ)
    (w:=w.succ) (b:=b.succ) ⟨row₀,of_decide_eq_true rfl⟩ (Force.carry j wm)
  apply pad (d:=max 84 (2^148+306)+48) _ (by decide)
  refine lev.elim (e:=2^148+306) ?_ (small (dep_in ..))
  rw [renIn]
  exact done s

/-- Joint refinement from one history, with no coordinate assumption on a. -/
theorem mergeAtHead (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0)
    (cut : Pf Γ (cutF x a c) 24) (u : Support Γ b x y z) :
    Merge Γ g a b x y c z := by
  have inY := (unpack lo).left.pf
  have top := Decide.NameChild.existsLevel (unpack hi).left.pf
  have highY := mono k (ordOfReg big) top lt inY
  have lv := Decide.NameChild.existsLevel inY
  have lim : Bounds Γ x y a := by
    constructor
    · intro m Δ f j w t i u v lt mem row
      have a₀ := Force.carry j reg
      rw [renReg] at a₀
      exact lowBound (k.map j) a₀ (lv.shiftExists j) (unpack (stepCarry j hi)).right.right.left
        lt mem row
    · intro m Δ f j w t i u v coord mem row
      have a₀ := Force.carry j reg
      rw [renReg] at a₀
      exact rev j t (ordOfReg (regularAt coord)) (rowStage (k.map j) (ordOfReg a₀)
        (Rank.carryIn j inY) mem row)
  exact ⟨k,hist,hi,lo,⟨cut,small (dep_cut ..)⟩,lim,u.left,u.right,u.split,
     u.rawZ,u.rankZ,pad highY (by decide)⟩

theorem atHead (F : Force.Site n) (frame : Frame Γ b F.carrier F.order)
    (pair : pairLaw n ∈ Γ) (k : Ground Γ) (rev : Reverse Γ a)
    (reg : Pf Γ (regularF a) 24) (big : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b x x) 0) (lo : Pf Γ (stepF g a y c) 0)
    (cut : Pf Γ (cutF x a c) 24) (u : Support Γ b x y z) :
    Pf Γ (Measure.Pinned.joint F x y) (2^200+600) := by
  exact (mergeAtHead k rev reg big lt hist hi lo cut u).refine F frame pair

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end

