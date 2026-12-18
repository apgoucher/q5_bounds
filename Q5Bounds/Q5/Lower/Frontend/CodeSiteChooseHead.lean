import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows

/-! # The actual mixed set restricts to its original head

A new row at τ has η∈τ. If it were below η then its coordinate and
η itself would also be below η, contradicting ordinal irreflexivity. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

open private Order.Compose.readRow from Q5Bounds.Q5.Lower.Frontend.CodeRowIndex
open private Decide.NameChild.first from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

/-- A coded row lies above its coordinate in the membership hierarchy. -/
private theorem coordinateLow (k : Ground Γ)
    (o : Pf Γ (ordinalFormula η) 48)
    (low : Pf Γ (inLevelF w η) 24)
    (rw : Pf Γ (rowF w τ i x b) 24) : Pf Γ (inLevelF τ η) (2^130+120) := by
  apply Order.Compose.readRow (d:=2^130) ⟨rw,of_decide_eq_true rfl⟩ (Order.Compose.small (dep_in ..))
  intro m Δ f ext l r left outer
  let P := ordered l r (f w)
  have h := k.map ext
  have j := Force.carry ext o
  rw [renOrd] at j
  have q := Decide.NameChild.first (y:=l) (z:=f w) (a:=r)
    (h.push P) (extra P j) (extra P (Rank.carryIn ext low))
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have r₀ := Decide.NameChild.first (y:=f τ) (a:=f i) h j (q.inlineProof outer)
    ⟨left,of_decide_eq_true rfl⟩
  rw [renIn]
  exact pad r₀ (by decide)

theorem Guard.high (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48)
    (low : Pf Γ (inLevelF w η) 24)
    (z : Guard Γ B D η e w p y τ i x a b 144) : Pf Γ .bot (2^156) := by
  let P := rowF w τ i x b
  have j := (coordinateLow (τ:=τ) (i:=i) (x:=x) (b:=b)
    (k.ground.push P) (extra P o) (extra P low) (get List.mem_cons_self)).inlineProof z.target
  have l := Decide.NameChild.down k.ground o j z.later
  have r := k.reverse (pad o (by decide)) (f:=id)
    (fun _ h => by rw [renameId]; exact h) η o (pad l (by decide))
  exact pad (ap (k.atOrdinal (pad o (by decide))).left.pf r) (by decide)

private theorem oldMember (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48) (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w M) 24) (low : Pf Γ (inLevelF w η) 24) :
    Pf Γ (.mem w H) (2^157) := by
  let P := fresh B D η e w
  have no : Pf (P :: Γ) .bot (2^156+339) := by
    apply withFresh (Q:=.bot) (d:=2^156) (B:=B) (D:=D) (η:=η) (e:=e) (w:=w)
      (get List.mem_cons_self) (of_decide_eq_true rfl)
    intro m Δ g j p y τ i x a b data
    have z := Force.comp (Joint.push Γ P) j
    have o' := carry z o
    rw [renOrd] at o'
    exact data.high (k.map z) o' (Rank.carryIn z low)
  have u : Hit Γ (orF (.mem w H) P) (max 26 24+25) := read h v
  exact pad (Decide.Graph.casesOr u (R:=.mem w H) (of_decide_eq_true rfl)
    (get (d:=0) List.mem_cons_self) (Greatest.Permutation.Switch.fromFalse no
      (of_decide_eq_true rfl))) (by decide)

open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

private theorem headMember (k : Ground Γ) (o : Pf Γ (ordinalFormula η) 48)
    (outer : Pf Γ (ordinalFormula b) 48) (lt : Pf Γ (.mem η b) 566)
    (lev : Pf Γ (level b V) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (rank : Pf Γ (inLevelF H η) 203) (v : Pf Γ (.mem w H) 0) :
    Goal Γ (Order.Compose.belongs w M η) (2^110) := by
  have u := Decide.NameChild.down k o rank v
  have layer : Hit Γ (ex (level b.succ 0)) 12 := by
    have z : depth (ex (level b.succ 0)) ≤ 430 := by
      rw [depth_ex]
      have l := levelDepth b.succ 0
      omega
    refine ⟨Goal.witness (P:=level b.succ 0) V ?_ z,z⟩
    rw [renLevel]
    exact done lev
  have wv := memOfIn (k.uniformAt outer) lev (Order.Compose.mono k outer layer lt u)
  have m := retain h wv (pad v (Nat.zero_le _))
  exact ((done m).leftRight (done u)).raise (by decide)

theorem headCut (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Pf Γ (ordinalFormula η) 48) (outer : Pf Γ (ordinalFormula b) 48)
    (lt : Pf Γ (.mem η b) 566) (lev : Pf Γ (level b V) 0)
    (h : Pf Γ (spec M V H B D η e) 0)
    (rank : Pf Γ (inLevelF H η) 203) :
    Pf Γ (cutF M η H) (2^157+30) := by
  let P := HF.Formula.mem 0 H.succ
  let Q := Order.Compose.belongs 0 M.succ η.succ
  have j := added P Γ
  have l := added Q Γ
  have r := carry j o
  have u := carry l o
  have v := carry j outer
  have e₀ := carry j lev
  have i := carry j h
  have y := carry l h
  rw [renOrd] at r u v
  rw [renLevel] at e₀
  rw [specMap] at i y
  have left := headMember (w:=0) (k.ground.map j) r v (carry j lt) e₀ i
    (Rank.carryIn j rank) (get List.mem_cons_self)
  have t : Hit (Q :: Γ.map (rename Fin.succ)) Q 0 :=
    ⟨get List.mem_cons_self,by
      have a := dep_in 0 η.succ
      simp only [Q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have right := oldMember (w:=0) (k.map l) u y t.left.pf t.right.pf
  exact (left.imp.leftRight (done right).imp).all (Order.Compose.small (dep_cut ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
