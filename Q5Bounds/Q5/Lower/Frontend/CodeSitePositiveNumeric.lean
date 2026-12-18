import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticBridge
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup

/-! # Relating live assignments to numerical answer addresses

Each in-scope variable has one common value for its term-table lookup
and its row in some bounded answer. The indices in the latter include
the extra dummy binders used in the numerical comparison.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

def CanHit (good : HF.Formula 1) (k : Nat) (p a b : Fin n) :=
  ex (andF (can good 0) (index k 0 p.succ a.succ b.succ))

theorem canHitMap (g : Fin n → Fin m) :
    rename g (CanHit good k p a b) = CanHit good k (g p) (g a) (g b) := by
  rw [CanHit,Line.rename_ex,Line.rename_and,renameCan,indexMap]
  rfl

theorem canHitSize (sg : depth good ≤ 1000) (hk : k ≤ 1) (p a b : Fin n) :
    depth (CanHit good k p a b) ≤ 1110 := by
  have s := canSize sg (0 : Fin (n+1))
  rw [CanHit,depth_ex,depth_and]
  have q := indexSize hk 0 p.succ a.succ b.succ
  omega

theorem hitAtAddress (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (atRow : Address Γ k i p a b h r w) (ok : Pf Γ (can good i) d) :
    Pf Γ (CanHit good k p a b) (max d 132+36) := by
  have z : Fits Γ (CanHit good k p a b) (max d 132+36) := by
    unfold CanHit
    apply Fits.some i
    rw [Line.rename_and,renameCan,indexMap]
    exact (done ok).and (done (atRow.read hk))
  exact z ((canHitSize sg hk ..).trans (by decide))

def assignRow (good : HF.Formula 1) (T σ r a i u x y j : Fin n) :=
  andF (number u) <| andF (number j) <| andF (plus i r j) <| andF (tagged 0 x i) <|
    andF (tripleF T x σ u) <| andF (tagged 0 y j) (CanHit good 0 y a u)

def assignedAt (good : HF.Formula 1) (T σ r a i : Fin n) :=
  ex (ex (ex (ex (assignRow good T.succ.succ.succ.succ σ.succ.succ.succ.succ
    r.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0))))

def Assigned (good : HF.Formula 1) (T σ N r a : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 N.succ).imp
    (assignedAt good T.succ σ.succ r.succ a.succ 0))

theorem assignRowMap (g : Fin n → Fin m) :
    rename g (assignRow good T σ r a i u x y j) =
      assignRow good (g T) (g σ) (g r) (g a) (g i) (g u) (g x) (g y) (g j) := by
  simp only [assignRow,Line.rename_and,Line.rename_number,Line.rename_plus,tagged,
    Line.rename_ex,Line.rename_num,Line.rename_pair,tripleMap,canHitMap]
  rfl

theorem assignedAtMap (g : Fin n → Fin m) :
    rename g (assignedAt good T σ r a i) = assignedAt good (g T) (g σ) (g r) (g a) (g i) := by
  simp only [assignedAt,Line.rename_ex,assignRowMap]
  rfl

theorem assignedMap (g : Fin n → Fin m) :
    rename g (Assigned good T σ N r a) = Assigned good (g T) (g σ) (g N) (g r) (g a) := by
  rw [Assigned,rename,rename,rename,assignedAtMap]
  rfl

theorem assignRowSize (sg : depth good ≤ 1000) (T σ r a i u x y j : Fin n) :
    depth (assignRow good T σ r a i u x y j) ≤ 1150 := by
  have s := canHitSize sg (k:=0) (by decide) y a u
  have p := Row.MP.Tag.tagSize (k:=0) (by decide) x i
  have q := Row.MP.Tag.tagSize (k:=0) (by decide) y j
  have h : depth (plus i r j) = 77 := AddAdvance.graphDepth i r j
  simp only [assignRow,depth_and,AddAdvance.numDepth,h,GuardRewrite.Lookup.tripleDepth]
  omega

theorem assignedAtSize (sg : depth good ≤ 1000) (T σ r a i : Fin n) :
    depth (assignedAt good T σ r a i) ≤ 1170 := by
  have h := assignRowSize sg T.succ.succ.succ.succ σ.succ.succ.succ.succ
    r.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0
  simp only [assignedAt,depth_ex]
  omega

theorem assignedSize (sg : depth good ≤ 1000) (T σ N r a : Fin n) :
    depth (Assigned good T σ N r a) ≤ 1180 := by
  have h := assignedAtSize sg T.succ σ.succ r.succ a.succ 0
  simp only [Assigned,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
