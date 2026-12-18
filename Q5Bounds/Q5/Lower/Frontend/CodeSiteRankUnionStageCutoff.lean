import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageOrder

/-! # Choosing the stage before any projection

The boundedness witness for the parent name gives a single ordinal β
below κ. A regular θ strictly between β and κ works for the whole name.
There is no later choice of θ indexed by a condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}
variable {θ J : Fin n}

open GraphKit.Orders (regularF regular limitStage)
open Order.Compose (bounded renBounded renReg small)
variable {β : Fin n}

private def offer (β θ κ : Fin n) := andF (.mem β θ) (andF (.mem θ κ) (regularF θ))

private theorem above (h : Pf Γ (Head.limitAt κ) 0) (l : Pf Γ (.mem β κ) 24) :
    Hit Γ (ex (offer β.succ 0 κ.succ)) 27 := by
  have sm : depth (Head.limitAt κ) ≤ 430 := by
    have s := Order.regularDepth
    simp only [Head.limitAt,depth_rename,limitStage,GraphKit.Orders.above,
      depth_and,depth,depth_ex]
    omega
  have t := Hit.mk h sm
  rw [Head.limitAt,limitStage,Line.rename_and] at t
  have a := t.right
  simp only [GraphKit.Orders.above,rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at a
  have b := a.atSlot β
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at b
  have u : Hit Γ ((HF.Formula.mem β κ).imp (ex (offer β.succ 0 κ.succ))) 26 := b
  exact u.ap l

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem install (a : CheckRank.Frame Γ κ L)
    (r : Pf Γ (regularF θ) 48) (lt : Pf Γ (.mem θ κ) 48)
    (lo : Pf Γ (.mem β θ) 24) (b : Pf Γ (bounded x β) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, CheckRank.Frame Δ (f θ) J → Pf Δ (.mem (f θ) (f κ)) 24 →
      Pf Δ (.mem (f x) J) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^105) := by
  let P := regularF θ
  let Q := HF.Formula.mem θ κ
  let Θ := Q :: P :: Γ
  have i : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have k : Pf Θ Q 24 := get List.mem_cons_self
  have fr := (a.map i).below k
  have h := fr.existsLevel
  have j := opening h
  have t := carry j (get (Γ:=Θ) (u:=P) (d:=24) (.tail _ List.mem_cons_self))
  rw [renReg] at t
  have stage : CheckRank.Frame _ θ.succ 0 :=
    ⟨fr.ground.map j,t,pad h.opened.pf (by decide)⟩
  have B := carry (comp i j) b
  rw [renBounded] at B
  have l := stage.into (carry (comp i j) lo) B
  have o := Order.Compose.Joint.push (level θ.succ 0 :: Θ.map (rename Fin.succ)) (.mem x.succ 0)
  have bad := body (comp i (comp j o)) 0 (stage.map o) (carry (comp j o) k)
    (get List.mem_cons_self)
  have z := h.elim (p:=.bot) (done (bad.inlineProof l)) (of_decide_eq_true rfl)
  exact pad ((z.inlineProof (Order.extra P lt)).inlineProof r) (by omega)

theorem chooseRegular (a : CheckRank.Frame Γ κ L)
    (lim : Pf Γ (Head.limitAt κ) 0) (l : Pf Γ (.mem x L) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J, CheckRank.Frame Δ θ J → Pf Δ (.mem θ (f κ)) 24 →
      Pf Δ (.mem (f x) J) 512 → Pf Δ .bot d) : Pf Γ .bot (d+2^110) := by
  have q := a.bound l
  have i := opening q
  have m := carry i lim
  rw [Head.limitAt,Line.rename_comp] at m
  have r := above (κ:=κ.succ) (β:=0) m q.opened.left.pf
  have j := opening r
  have b := carry j q.opened.right.pf
  rw [renBounded] at b
  have bad := install (θ:=0) (β:=1) (a.map (comp i j))
    r.opened.right.right.pf r.opened.right.left.pf r.opened.left.pf b (d:=d)
    (fun k J F l s => body (comp i (comp j k)) _ J F l s)
  have u := r.elim (p:=.bot) (done bad) (of_decide_eq_true rfl)
  exact pad (q.elim (p:=.bot) (done u) (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
