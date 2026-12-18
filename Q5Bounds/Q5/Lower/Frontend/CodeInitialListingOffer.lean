import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLink
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingClean

/-! # Publishing moves and inserting legal values at checked indices -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

/-- The bound slot 0 is the new value, followed by the checked index. -/
def resultF : HF.Formula 6 := rename (slots 1 0 2 3 4 5) nextF

def present (w : Site n) (p i Y B F S : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (tail B F S Y)) (ex resultF)

theorem presentDepth : depth (ex resultF) ≤ 80 := by
  rw [depth_ex,resultF,depth_rename]; have := nextDepth; omega

/-- The actual matrix for the middle conjunct of the sequence formula. -/
def foundF : HF.Formula 5 := andF (.mem 0 4) (entry 2 1 0)
def found (w : Site n) (p T t Y i : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (three T t Y)) (ex foundF)

def supply : HF.Formula 3 := .all (.imp (.mem 0 2) (ex foundF))

theorem presentMap (f : Fin n → Fin m) :
    rename f (present w p i Y B F S) = present (w.map f) (f p) (f i) (f Y) (f B) (f F) (f S) := by
  unfold present tr
  rw [Hierarchy.FirstHead.renameAtomic,rowMap]; rfl

theorem vectorMap (f : Fin n → Fin m) (i T t Y : Fin n) :
    f ∘ Fin.cases i (three T t Y) = Fin.cases (f i) (three (f T) (f t) (f Y)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))

theorem foundMap (f : Fin n → Fin m) :
    rename f (found w p T t Y i) = found (w.map f) (f p) (f T) (f t) (f Y) (f i) := by
  unfold found tr
  rw [Hierarchy.FirstHead.renameAtomic,vectorMap]; rfl

private theorem memLeaf {σ : Fin 5 → Fin n} (h : Pf Γ (memAt w p (σ 0) (σ 4)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 4)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem publish (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (present w p i Y B F S) (max d (2^239)+1500) := by
  unfold present
  refine forceEx (φ:=resultF) (i:=b) (d:=d) C.O vp .arrow (presentDepth.trans (by decide)) ?_
  rw [resultF,reindex,slotsMap]
  exact h

private theorem offered {σ : Fin 5 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p (σ 0) (σ 4)) (2^247))
    (l : Pf Γ (Link w p (σ 2) (σ 1) (σ 0)) (2^248+18000)) :
    Pf Γ (tr p w.carrier w.order σ foundF) (2^248+19600) := by
  unfold foundF
  refine forceBoth (P:=.mem 0 4) (S:=entry 2 1 0) (σ:=σ) (d:=2^247) (e:=2^248+18000)
    C.A C.O vp (.inr ⟨0,4,rfl⟩) .arrow (by decide +kernel) (memLeaf (σ:=σ) mem) ?_
  rw [show entry (2:Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact l

theorem Allocated.offer (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^245))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (yes : Pf Γ (nextAt w p i b Y B F S) 0) :
    Pf Γ (found w p T t Y i) (2^248+21100) := by
  have link := tab.toLink C vp vq pq parent lt ck yes
  have mem := nextMember C.A C.O vp yes
  let σ : Fin 4 → Fin n := Fin.cases i (three T t Y)
  let ρ : Fin 5 → Fin n := Fin.cases b σ
  have h := offered (σ:=ρ) C vp (pad mem (by decide)) link
  exact forceEx (φ:=foundF) (σ:=σ) (i:=b) C.O vp .arrow (by decide +kernel) h

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
