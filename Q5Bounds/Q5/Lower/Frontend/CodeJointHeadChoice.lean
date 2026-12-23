import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadRanks

/-! # Choosing a regular head and its computed level

Specialize the actual cofinality clause at h below b. Keep the new
limit-stage predicate for use in projection. The proof of existence of
its level comes from restriction of the computation at b. The level
belongs to M because each of its elements lies at rank c below b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private ForcedFinish.Link.top_depth from Q5Bounds.Q5.Lower.Frontend.CodeLinkData
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

def cofinal (b : Fin n) := rename (fun _ => b) cofinalHeads
def limitAt (c : Fin n) := rename (fun _ => c) limitStage

theorem carryCofinal (i : Force.extend f Γ Δ) (p : Pf Γ (cofinal b) d) :
    Pf Δ (cofinal (f b)) d := by
  have t := carry i p
  rw [cofinal,Line.rename_comp] at t
  exact t

private def chosen (h c b : Fin n) := andF (.mem h c) (andF (.mem c b)
  (rename (fun _ => c) goodHead))

private def selected (G : HF.Formula 1) (h c b : Fin n) := andF (.mem h c) (andF (.mem c b)
  (rename (fun _ => c) G))

private def ample (G : HF.Formula 1) (b : Fin n) := rename (fun _ : Fin 1 => b)
  (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0)
    (andF (.mem 0 2) (rename (fun _ => 0) G))))))

private theorem aboveAbstract (G : HF.Formula 1) (v : Pf Γ (ample G b) 48) (a : Pf Γ (.mem h b) 24)
    (size : depth (ample G b) ≤ 710) :
    Order.Given Γ (ex (selected G h.succ 0 b.succ)) 51 := by
  have f := (v.allE h).enlarge (max_le le_rfl
    ((Nat.le_add_right _ 64).trans (Order.space size))) le_rfl
  have aux {P : HF.Formula (n+1)} (d : depth (.all P) ≤ 710) :
      depth (rename (SetProof.atSlot h) P) ≤ 710 := by
    rw [depth_rename]; rw [depth] at d; omega
  have j := aux size
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp] at f j
  change Pf Γ ((HF.Formula.mem h b).imp (ex (selected G h.succ 0 b.succ))) 50 at f
  change depth ((HF.Formula.mem h b).imp (ex (selected G h.succ 0 b.succ))) ≤ 710 at j
  exact Order.Given.mk (ap f a) (by rw [depth] at j; omega)

private theorem above (v : Pf Γ (cofinal b) 48) (a : Pf Γ (.mem h b) 24) :
    Order.Given Γ (ex (chosen h.succ 0 b.succ)) 51 := by
  have size : depth (cofinal b) ≤ 710 := by
    rw [cofinal,depth_rename]
    exact ForcedFinish.Link.top_depth.trans (by decide)
  exact aboveAbstract goodHead v a size

theorem levelIn (a : CheckRank.Frame Γ b M) (j : Pf Γ (.mem c b) 24)
    (l : CheckRank.Frame Γ c L) : Pf Γ (.mem L M) (2^120) := by
  let D := HF.Formula.mem 0 L.succ
  have m := (l.map (Order.added D Γ)).lev
  have s := inOfMem (x:=0) m (get (d:=0) List.mem_cons_self)
  have r := (done s).imp.all (small (boundedDepth L c))
  exact pad (a.into j r) (by decide)

structure Level (Γ : List (HF.Formula n)) (b M c L : Fin n) : Prop where
  small : Pf Γ (.mem c b) 24
  limitStage : Pf Γ (limitAt c) 72
  frame : CheckRank.Frame Γ c L
  inside : Pf Γ (.mem L M) (2^120)

theorem Level.map (s : Level Γ b M c L) (i : Force.extend f Γ Δ) :
    Level Δ (f b) (f M) (f c) (f L) := by
  have v := carry i s.limitStage
  rw [limitAt,Line.rename_comp] at v
  exact ⟨carry i s.small,v,s.frame.map i,carry i s.inside⟩

private theorem atLevel (a : CheckRank.Frame Γ b M) (bc : Pf Γ (.mem c b) 48)
    (lim : Pf Γ (limitAt c) 72) (r : Pf Γ (regularF c) 96)
    (old : Pf Γ (.mem h c) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L → Pf Δ (.mem (f h) c) 24 → Pf Δ .bot (2^120+50*T)) :
    Pf Γ .bot (2^120+50*T+54) := by
  have j := Force.addContext Γ (HF.Formula.mem c b)
  have l := Force.addContext (HF.Formula.mem c b :: Γ) (regularF c)
  have g := comp j l
  have small := get (Γ:=regularF c :: HF.Formula.mem c b :: Γ)
    (d:=24) (.tail _ List.mem_cons_self)
  have z := (a.map g).below small
  have e := Order.added (level c.succ 0) (regularF c :: HF.Formula.mem c b :: Γ)
  have reg := carry e (get (Γ:=regularF c :: HF.Formula.mem c b :: Γ)
    (d:=24) List.mem_cons_self)
  rw [renReg] at reg
  have low : CheckRank.Frame _ c.succ 0 :=
    ⟨z.ground.map e,reg,pad z.existsLevel.opened.pf (by decide)⟩
  have l' := carry e (Order.extra (regularF c) (Order.extra (HF.Formula.mem c b) lim))
  rw [limitAt,Line.rename_comp] at l'
  have q := body (comp g e) c.succ 0
    ⟨carry e small,l',low,levelIn (a.map (comp g e)) (carry e small) low⟩
    (carry (comp j (comp l e)) old)
  have h' := z.existsLevel.elim (p:=.bot) (e:=2^120+50*T) (done q) (of_decide_eq_true rfl)
  have r' : Pf (HF.Formula.mem c b :: Γ) .bot (2^120+50*T+51) := by
    apply ((Order.extra (HF.Formula.mem c b) r).cut h').enlarge _ (by decide)
    have sm := regDepth c
    simp only [price,depth,K]
    omega
  exact (bc.cut r').enlarge (of_decide_eq_true rfl) (by decide)

theorem choose (a : CheckRank.Frame Γ b M) (p : Pf Γ (cofinal b) 48)
    (i : Pf Γ (.mem h b) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L → Pf Δ (.mem (f h) c) 24 → Pf Δ .bot (2^120+50*T)) :
    Pf Γ .bot (51*T) := by
  have u := above p i
  let B := chosen h.succ 0 b.succ
  let Δ := B :: Γ.map (rename Fin.succ)
  have size := Order.Given.size u
  rw [depth_ex] at size
  have v : Order.Given Δ B 0 := Order.Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans size)
  have k := Order.added B Γ
  have bc := Order.Given.pf (Order.Given.left (Order.Given.right v))
  have head := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.right v)))
  have r : Pf Δ (regularF 0) 96 := Order.Given.pf (Order.Given.left (Order.Given.split head))
  have lim : Pf Δ (limitAt 0) 72 := Order.Given.pf head
  have i' := atLevel (a.map k) bc lim r (Order.Given.pf (Order.Given.left v))
    (fun j => body (comp k j))
  exact pad ((Order.Given.pf u).exE (q:=.bot) i' (Order.space (Order.Given.size u)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
