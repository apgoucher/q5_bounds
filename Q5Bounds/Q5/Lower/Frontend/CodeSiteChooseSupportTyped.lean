import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase

/-! # The typing clause of raw support for mixed conditions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

open PinBuild
open private Five.inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem originalType (h : SupportData Γ B D s η δ)
    (r : Guard Γ B D η e w p y τ i x a b 144) : Hit Γ (typedParts τ i x a) 23000 := by
  let P := HF.Formula.mem y D
  let R := raw y
  let S := hasF y τ i x a
  have k := rawOfMember (extra P h.target) (p:=y) (get List.mem_cons_self)
  have v := k.pf.inlineProof r.image
  have E := (h.laws.ground.equality.push R).push S
  have q := typeAtHas E
    (y:=y) (τ:=τ) (i:=i) (x:=x) (a:=a)
    ⟨get (.tail _ List.mem_cons_self),k.size⟩ (get List.mem_cons_self)
  exact ⟨pad ((q.pf.inlineProof (extra R r.source)).inlineProof v) (by decide),q.size⟩

theorem guardLevel (h : SupportData Γ B D s η δ)
    (r : Guard Γ B D η e w p y τ i x a b 144) :
    Pf Γ (inLevelF b τ) (2^113) := by
  have orig := originalType h r
  have l := orig.right.right.right.pf
  let P := HF.Formula.mem p B
  let X := inLevelF a τ
  let Y := inLevelF p τ
  let Z := unionF a p b
  let C := coordinateF τ
  have v := (Five.inRank (extra P h.source) (y:=p) (get List.mem_cons_self)).inlineProof r.selector
  have cc := orig.left.pf
  have ord : Pf Γ (ordinalFormula τ) 24000 := by
    have co := orig.left
    rw [coordinateF,Line.rename_and] at co
    have rr : Hit Γ (regularF τ) 23048 := co.left
    rw [regularF,GraphKit.Orders.regular,Line.rename_and] at rr
    exact pad rr.left.pf (by decide)
  have lt := h.below ord r.later
  have m := Order.Compose.mono h.laws.ground ord (Decide.NameChild.existsLevel l) lt v
  let U := Force.comp (Force.comp (Force.comp (Joint.push Γ X) (Joint.push _ Y))
    (Joint.push _ Z)) (Joint.push _ C)
  have out := Joint.GuardRow.inside (s:=τ) (x:=a) (y:=p) (z:=b)
    (h.laws.map U) (regularAt (get List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (Joint.GuardRow.covered (get (.tail _ List.mem_cons_self)))
  have d := out.inlineProof (extra Z (extra Y (extra X cc)))
  have t := d.inlineProof (extra Y (extra X r.united))
  exact pad ((t.inlineProof (extra X m)).inlineProof l) (by decide)

theorem Guard.typedAt (r : Guard Γ B D η e w p y τ i x a b 144)
    (h : SupportData Γ B D s η δ) :
    Hit Γ (typed w τ i x b) (2^114) := by
  have orig := originalType h r
  have body := (done r.target).leftRight ((done orig.left.pf).leftRight
    ((done orig.right.left.pf).leftRight ((done orig.right.right.left.pf).leftRight
      (done (guardLevel h r)))))
  exact ⟨pad (body (typedSize ..)) (by decide),typedSize ..⟩

theorem typeSize (w : Fin n) : depth (hasType w) ≤ 430 := by
  have k := dep_coord (3 : Fin (n+4))
  have l := dep_in 1 (3 : Fin (n+4))
  have u := dep_in 0 (3 : Fin (n+4))
  have s : depth (rowF w.succ.succ.succ.succ 3 2 1 0) ≤ 64 := of_decide_eq_true rfl
  simp only [hasType,typed,depth_ex,depth_and,depth]
  omega

theorem renType (j : Fin n → Fin m) (w : Fin n) :
    rename j (hasType w) = hasType (j w) := by
  simp only [hasType,typed,Line.rename_ex,Line.rename_and,renRow,renCoord,renIn,rename]
  rfl

theorem packageType (r : Hit Γ (typed w τ i x b) d) : Pf Γ (hasType w) (d+48) := by
  suffices h : Goal Γ (hasType w) (d+48) from h (typeSize w)
  unfold hasType
  apply Goal.witness τ
  rw [Line.rename_ex]
  apply Goal.witness i
  rw [Line.rename_ex,Line.rename_ex]
  apply Goal.witness x
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Goal.witness b
  simp only [typed,Line.rename_and,renRow,renIn,renCoord,rename]
  exact done r.pf

theorem rowsTyped (h : SupportData Γ B D s η δ)
    (mix : Pf Γ (spec M V H B D η e) 0) (head : Hit Γ (raw H) 72) :
    Goal Γ (allTyped M) (2^115) := by
  let P := HF.Formula.mem 0 M.succ
  let U := fresh B.succ D.succ η.succ e.succ 0
  let i := added P Γ
  have v := carry i mix
  rw [specMap] at v
  have z : Hit (P :: Γ.map (rename Fin.succ))
      (orF (.mem 0 H.succ) U) 51 := read v (get (u:=P) (d:=0) List.mem_cons_self)
  let j := Force.comp i (Joint.push _ U)
  have old := ((head.shiftRaw i).under (.mem 0 H.succ)).typeAt
    (w:=0) (get (d:=0) List.mem_cons_self)
  have new : Pf (U :: P :: Γ.map (rename Fin.succ)) (hasType 0) (2^114+48+339) := by
    refine withFresh (B:=B.succ) (D:=D.succ) (η:=η.succ) (e:=e.succ) (w:=0)
      (d:=2^114+48) (get List.mem_cons_self) (typeSize ..) ?_
    intro m Δ f u p y τ i x a b g
    rw [renType]
    exact packageType (g.typedAt (h.map (Force.comp j u)))
  exact (done (Decide.Graph.casesOr z (typeSize ..) old.pf new)).imp.all.raise (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
