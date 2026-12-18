import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterEntry
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean

/-! # The retained entries are clean

The original name supplies liveness of the first coordinate. A singleton
in the second coordinate identifies the very condition in the filter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide
variable {W κ U b M : Fin n}

theorem split (s : depth P ≤ 9000) (u : Pf Γ (facts P w A ρ t z r) 0) :
    Pf Γ (doubleton r r z) 48 ∧ Pf Γ (Force.valid w r) 512 ∧
    Pf Γ (Atoms.EqLogic.active w r t A) 512 ∧ Pf Γ (tr w r (Fin.cases t ρ) P) 512 := by
  have h := factsDepth s w A ρ t z r
  have i := roomForRow (h.trans (by decide))
  have l := u.right i
  simp only [facts,depth_and] at h
  have j : price (andF (Force.valid w r) (andF (Atoms.EqLogic.active w r t A)
      (tr w r (Fin.cases t ρ) P))) ≤ K := roomForRow (by simp only [depth_and]; omega)
  have m := l.right j
  have k : price (andF (Atoms.EqLogic.active w r t A)
      (tr w r (Fin.cases t ρ) P)) ≤ K := roomForRow (by rw [depth_and]; omega)
  exact ⟨pad (u.left i) (by decide),pad (l.left j) (by decide),
    pad (m.left k) (by decide),pad (m.right k) (by decide)⟩

theorem labelValid (E : Order.EqEnv Γ) (v : Pf Γ (Force.valid w r) 512)
    (c : Pf Γ (doubleton r r z) 48) : Pf Γ (Live.label w.carrier z) 1024 := by
  let D := doubleton 0 0 z.succ
  have i := Order.added D Γ
  have u : Pf (D :: Γ.map (rename Fin.succ)) D 48 := get List.mem_cons_self
  have g : Pf _ (doubleton r.succ r.succ z.succ) 48 := carry i c
  have l := Order.singletonOut g ((E.map i).leftMem u)
  have a := ap ((E.map i).mem ((E.map i).symm l) ((E.map i).refl w.carrier.succ)) (carry i v)
  exact a.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem entryClean (a : FamilySite.Data Γ w W κ U b M) (s : depth P ≤ 9000)
    (v : Pf Γ (named w A) 512) (u : Pf Γ (label P w A ρ t z) 470000) :
    Pf Γ (Family.entryClauses w.carrier w.names t z) (2^140) := by
  let B := facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0
  have i := Order.added B Γ
  have e : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  obtain ⟨c,q,h,_⟩ := split s e
  have k := a.map i
  have l := NameChild.ofActive k.high.ground (Order.Compose.ordOfReg k.high.reg)
    k.names (Foundation.carryName i v) h
  have g := labelValid k.high.ground.equality q c
  change Pf Γ (ex B) 470000 at u
  apply pad (u.exE (e:=2^130) (q:=Family.entryClauses w.carrier w.names t z)
    ?_ ?_ (of_decide_eq_true rfl)) (by decide)
  · exact pad (l.andI g (of_decide_eq_true rfl)) (by decide)
  · have := labelDepth s w A ρ t z
    change price (label P w A ρ t z) + 64 ≤ K
    unfold price K; omega

theorem rows (a : FamilySite.Data Γ w W κ U b M) (s : depth P ≤ 9000)
    (v : Pf Γ (named w A) 512) (u : Pf Γ (spec P w L A ρ h) 0) :
    Live.Rows Γ w h := by
  intro m Δ f i t z e
  have g := carry i u
  rw [renSpec] at g
  exact entryClean (a.map i) s (Foundation.carryName i v)
    (entryRows (a.map i).high.ground.equality s g e)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
