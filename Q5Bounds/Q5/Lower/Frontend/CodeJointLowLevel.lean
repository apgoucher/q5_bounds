import Q5Bounds.Q5.Lower.Frontend.CodeComposeFinish
import Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

/-! # When an ordinal belongs to a level, all its level belongs there

The two rank bounds descend together. If t is bounded by u < c
and x by v < t, then v lies in V_u. The induction at u gives
x ⊆ V_u. This avoids any ordinal trichotomy assumption.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}

open Line.Ground (beforeF progressiveF inductionF)
open Foundation (close)
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

def claim (c : Fin n) : HF.Formula n :=
  .all (.all ((ordinalFormula c.succ.succ).imp ((ordinalFormula 1).imp
    ((inLevelF 1 c.succ.succ).imp ((inLevelF 0 1).imp (inLevelF 0 c.succ.succ))))))

def priorAt (c : Fin n) : HF.Formula n := .all (.imp (.mem 0 c.succ) (claim 0))

def law := close (inductionF (claim (0 : Fin 1)))

theorem insert (h : Background Ω) : Background (closedAtInput law :: Ω) :=
  h.consClosed (Foundation.ordinary (claim (0 : Fin 1)) (by decide) (by decide +kernel)) le_rfl le_rfl

theorem renClaim (f : Fin n → Fin m) (c : Fin n) :
    rename f (claim c) = claim (f c) := by
  simp only [claim,rename,renOrd,renIn]
  rfl

theorem renPriorAt (f : Fin n → Fin m) (c : Fin n) :
    rename f (priorAt c) = priorAt (f c) := by
  rw [priorAt,rename,rename,rename,renClaim]
  rfl

theorem size (c : Fin n) : depth (claim c) ≤ 100 := by
  have a := dep_in (1 : Fin (n+2)) c.succ.succ
  have b := dep_in (0 : Fin (n+2)) 1
  have l := dep_in (0 : Fin (n+2)) c.succ.succ
  have d := ordDepth c.succ.succ
  have e := ordDepth (1 : Fin (n+2))
  simp only [claim,depth]
  omega

private theorem useClaim (h : Hit Γ (claim c) d) (t x : Fin n) :
    Hit Γ ((ordinalFormula c).imp ((ordinalFormula t).imp
      ((inLevelF t c).imp ((inLevelF x t).imp (inLevelF x c))))) (d+4) := by
  unfold claim at h
  have j := h.atSlot t
  rw [rename] at j
  have k := j.atSlot x
  simp only [rename,renOrd,renIn] at k
  exact k

private theorem bound (ih : Pf Γ (priorAt c) 0) (o : Pf Γ (ordinalFormula c) 0)
    (p : Pf Γ (ordinalFormula t) 0) (l : Pf Γ (.mem u c) 24)
    (m : Pf Γ (bounded t u) 24) (j : Pf Γ (.mem v t) 24)
    (a : Pf Γ (bounded x v) 24) : Pf Γ (lowerBound x c) 256 := by
  have z := size (0 : Fin (n+1))
  have f := (Hit.mk ih (by simp only [priorAt,depth]; omega)).atSlot u
  rw [rename,rename,renClaim] at f
  have h := (f.ap l).map (up Γ)
  rw [renClaim] at h
  have mv := (Hit.mk m (small (boundedDepth ..))).atSlot v
  rw [rename,renIn] at mv
  have w := useClaim h v.succ 0
  have w' := ((w.ap (carry (up Γ) (ordinalDown o l))).ap
    (carry (up Γ) (ordinalDown p j))).ap (Rank.carryIn (up Γ) (mv.ap j).pf)
  have y := (Hit.mk a (small (boundedDepth ..))).fresh.start
  have b : Pf Γ (bounded x u) 175 :=
    pad ((done (ap (extra _ w'.pf) y.pf)).imp.all (small (boundedDepth ..))) (by decide)
  exact pad (lowerOfBound l b) (by decide)

private theorem step (k : Ground Γ) (ih : Pf Γ (priorAt c) 0)
    (o : Pf Γ (ordinalFormula c) 0) (p : Pf Γ (ordinalFormula t) 0)
    (l : Pf Γ (inLevelF t c) 0) (m : Pf Γ (inLevelF x t) 0) :
    Pf Γ (inLevelF x c) (2^100+768) := by
  let U := andF (.mem 0 c.succ) (bounded t.succ 0)
  let V := andF (.mem 0 t.succ.succ) (bounded x.succ.succ 0)
  have f := added U Γ
  have j := added V (U :: Γ.map (rename Fin.succ))
  have a := Hit.mk (lowerOfIn (k.uniformAt o) l) (small (lowerDepth ..))
  have b := (Hit.mk (lowerOfIn (k.uniformAt p) m) (small (lowerDepth ..))).map f
  rw [renLower] at b
  have z := carry (comp f j) ih
  rw [renPriorAt] at z
  have r := carry j a.opened.right.pf
  rw [renBounded] at r
  have bnd := bound (t:=t.succ.succ) (x:=x.succ.succ) (u:=1) (v:=0) z (carry (comp f j) o) (carry (comp f j) p)
    (carry j a.opened.left.pf) r b.opened.left.pf b.opened.right.pf
  have h : Pf (U :: Γ.map (rename Fin.succ)) (lowerBound x.succ c.succ) (2^100+179) := by
    refine b.elim (e:=256) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done bnd
  have h' : Pf Γ (lowerBound x c) (2^100+227) := by
    refine a.elim (e:=2^100+179) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done h
  exact pad (fromLower k o (Decide.NameChild.existsLevel l) h') (by decide)

private theorem progress (k : Ground Γ) :
    Pf Γ (.all (.imp (priorAt 0) (claim 0))) (2^100+800) := by
  let U := priorAt (0 : Fin (n+1))
  let V := (U :: Γ.map (rename Fin.succ))
  let Θ := (V.map (rename Fin.succ)).map (rename Fin.succ)
  let Λ := inLevelF 0 1 :: inLevelF 1 2 :: ordinalFormula 1 :: ordinalFormula 2 :: Θ
  have a : Pf V U 0 := get List.mem_cons_self
  have i : Force.extend (Fin.succ ∘ Fin.succ) V Λ :=
    comp (up V) (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))))
  have h := carry i a
  rw [show U = priorAt 0 from rfl,renPriorAt] at h
  have z : Pf Λ (inLevelF 0 2) (2^100+768) := step ((k.next U).map i) h
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r := size (0 : Fin (n+1))
  have s := size (0 : Fin (n+2))
  have l : Goal Γ (.all (.imp (priorAt 0) (claim 0))) (2^100+790) :=
    (done z).imp.imp.imp.imp.all.all.imp.all
  exact pad (l (by simp only [priorAt,depth]; omega)) (by decide)

theorem proveAll (k : Ground Γ) (h : closed n law ∈ Γ) :
    Pf Γ (.all (claim 0)) (2^101) := by
  have a : Pf Γ (closed n (inductionF (claim (0 : Fin 1)))) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,rename,renClaim] at a
  have u : Pf Γ ((HF.Formula.all (.imp (priorAt 0) (claim 0))).imp (.all (claim 0))) 0 := a
  exact pad (ap u (progress k)) (by decide)

theorem includeLevel (h : Pf Γ (.all (claim 0)) (2^101))
    (o : Pf Γ (ordinalFormula c) 48) (p : Pf Γ (ordinalFormula t) 48)
    (l : Pf Γ (inLevelF t c) (2^102)) (m : Pf Γ (inLevelF x t) 24) :
    Pf Γ (inLevelF x c) (2^102+8) := by
  have r := size (0 : Fin (n+1))
  have a := (Hit.mk h (by rw [depth]; omega)).atSlot c
  rw [renClaim] at a
  exact pad (((((useClaim a t x).ap o).ap p).ap l).ap m).pf (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
