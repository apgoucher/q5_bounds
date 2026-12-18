import Q5Bounds.Q5.Lower.Frontend.CodeNumericInduction

/-! # Numericity at the initial site and under arbitrary extension -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

attribute [local irreducible] Force.tr
namespace Numericity
open Search.Reflection (representative cover Coverage)
open private Line.rename_comp Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

structure Facts (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  data : Foundation.Data Γ w
  closed : NameClosure Γ w
  cases : Cases Γ w
  law : Order.closed n ax ∈ Γ

theorem Facts.map (h : Facts Γ w) (i : Force.extend f Γ Δ) :
    Facts Δ (w.map f) := by
  have a := i _ h.law
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at a
  exact ⟨h.data.map i,NameClosure.map h.closed i,Cases.map h.cases i,a⟩

theorem Facts.use (h : Facts Γ w) (v : Pf Γ (valid w p) T)
    (na : Pf Γ (number a) J) (chk : Pf Γ (checkAt x a) J)
    (l : Pf Γ (named w x) J) : Pf Γ (numeric w p x) (2^251+3) := by
  let D := valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ h
  have r : Facts D w := h.map i
  have u := run (p:=p) r.data r.closed r.cases (get List.mem_cons_self) r.law
  have a := consequence (x:=x) (a:=a) u (na.weaken (fun _ j => .tail _ j))
    (chk.weaken (fun _ j => .tail _ j)) (l.weaken (fun _ j => .tail _ j))
  apply (v.cut a).enlarge _ (by decide)
  have u := numericDepth w p x
  simp only [price,depth,valid,K]; omega

theorem repDepth (w : Site n) (p a x : Fin n) : depth (representative w p a x) ≤ 5000 := by
  have h := numericDepth w p x
  have s := checkDepth x a
  unfold numeric at h
  simp only [representative,depth_and,named,depth]
  omega

theorem Facts.coverAt (h : Facts Γ w) (v : Pf Γ (valid w p) T)
    (num : Pf Γ (number a) 512) (all : Pf Γ (ex (checkAt 0 a.succ)) J)
    (live : Live Γ w) : Pf Γ (cover w p a) (2^251+200) := by
  let w' := w.map Fin.succ
  let D := checkAt 0 a.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have g : Pf D (checkAt 0 a.succ) 512 := get List.mem_cons_self
  have na := carry i num
  rw [Line.rename_number] at na
  have l : Pf D (named w' 0) J := live i _ _ na g
  have b := (h.map i).use (carryValid i v) (pad na (by decide)) (pad g (by decide)) l
  have k := checkDepth (0 : Fin (n+1)) a.succ
  have s := numericDepth w' p.succ 0
  have t := repDepth w' p.succ a.succ 0
  have sub : price (andF (named w' 0) (numeric w' p.succ 0)) ≤ K :=
    room (by simp only [depth_and,named,depth]; omega)
  have yes : Pf D (representative w' p.succ a.succ 0) (2^251+51) :=
    g.andI (l.andI b sub) (room (t.trans (by decide)))
  have cp : price (cover w p a) + 64 ≤ K := by
    rw [cover,price,depth_ex]
    unfold w' at t
    unfold K; omega
  have out := yes.exFresh (le_trans (Nat.le_add_right _ 64) cp)
  apply pad (all.exE (q:=cover w p a) out _ cp) (by decide)
  rw [price,depth_ex]
  unfold K; omega

theorem Facts.coverage (h : Facts Γ w) (all : Total Γ) (live : Live Γ w) :
    Coverage Γ w := by
  intro m Δ f i p x v num
  let D := number x :: Δ
  have j : Force.extend id Δ D := Atoms.EqLogic.keep fun _ k => .tail _ k
  have na : Pf D (number x) 512 := get List.mem_cons_self
  have a := comp i j
  have z : Facts D (w.map f) := h.map a
  have l : Live D (w.map f) := fun t => live (comp a t)
  have s := z.coverAt (p:=p) (carryValid j v) na (all a _ na) l
  apply (num.cut s).enlarge _ (by decide)
  have r := repDepth ((w.map f).map Fin.succ) p.succ x.succ 0
  have k : depth (number x) ≤ 1000 := of_decide_eq_true rfl
  simp only [price,cover,depth_ex,depth,K]; omega

open Prepared (checkSlots localAt location)
open private Prepared.numericInput from Q5Bounds.Q5.Lower.Frontend.CodePreparedReject
open private Prepared.fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

/-- Exactly the number field needed for the initial rejection test. -/
theorem Facts.input {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (h : Facts (localAt Ω R) location) (sm : depth R ≤ 2^252) :
    Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252) := by
  have b : Pf (localAt Ω R) (rename (fun _ => 5) Line.acceptable) 0 := by
    rw [show (fun _ : Fin 1 => (5 : Fin 6)) = Prepared.shiftSlots 1 5
      from funext (Fin.cases rfl fun i => i.elim0)]
    exact get (.tail _ (.tail _ (List.mem_map_of_mem List.mem_cons_self)))
  have f := Prepared.fiveFields (Γ:=localAt Ω R) (Prepared.bearingSize sm)
    (.tail _ List.mem_cons_self)
  exact pad (h.use (x:=4) (a:=5) f.2.2.1 (pad (Prepared.numericInput b) (by decide))
    (pad f.2.1 (by decide)) (pad f.2.2.2.1 (by decide))) (by decide)

open private Prepared.point from Q5Bounds.Q5.Lower.Frontend.CodePrepared

/-- The live input and numerical reflection use the same site data. -/
theorem Facts.atInput {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (h : Facts (atSite Ω) progressSite) (sm : depth R ≤ 2^252) :
    Pf (localAt Ω R) (tr location 0 checkSlots (number (0 : Fin 1))) (2^252) := by
  have i : Force.extend Prepared.point (atSite Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have e : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun j => j.elim0)
      rw [Line.rename_comp,e]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  exact (h.map i).input sm

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
