import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase
import Q5Bounds.Q5.Lower.Frontend.CodeNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # The successor graph on check names

The second input is unused. Put the output before the predecessor
to reuse the forced successor law and its two membership inclusions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Successor
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Decide.succAt from Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
  {σ τ : Fin 3 → Fin n} {x y u v : Fin n}

attribute [local irreducible] Force.tr checkAt

def R : HF.Formula 3 := successor 0 2

private theorem asWitness (w : Site n) (p : Fin n) (τ : Fin 3 → Fin n) :
    tr w p τ R =
      tr w p (Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)) (successor 1 0) := by
  let f : Fin 4 → Fin 3 := Fin.cases 2 (fun _ => 0)
  have e : R = rename f (successor 1 0) := rfl
  rw [e,Force.trRename,show τ ∘ f = Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)
    from funext (Fin.cases rfl (fun _ => rfl))]

theorem low (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Args Γ w σ τ) (g : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (2^250) := by
  let D := successor (σ 0) (σ 2) :: checkAt (τ 0) (σ 0) ::
    checkAt (τ 2) (σ 2) :: Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ h)))
  have k : CheckRules D w := r.map i
  have step : Extension D w (τ 0) (τ 2) :=
    Decide.extension (a:=σ 0) (b:=σ 2) k.eq k.data (Decide.children k.eq w)
      k.realise k.unique (get (.tail _ List.mem_cons_self))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have vp : Pf D (Force.valid w p) 512 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have out := Decide.succAt (Fin.cases (τ 2) (fun _ : Fin 3 => τ 0)) k.data vp step
  rw [asWitness]
  apply pad (out.supplyAll (e:=T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | hz
  · exact g
  · exact a.check 0
  · exact a.check 2
  · exact v
  · exact get hz

theorem forward (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Args Γ w σ τ) (g : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (96*T) :=
  pad (low r v a g) (by decide)

private theorem compare (r : CheckRules Γ w) (c : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hu : Pf Γ (named w u) 512) (hv : Pf Γ (named w v) 512)
    (l : Pf Γ (tr w p (three x y u) R) Fh)
    (h : Pf Γ (tr w p (three x y v) R) Fh) :
    Pf Γ (eqAt w p u v) (2^247+24) := by
  rw [asWitness] at l h
  exact equalByMembers r.data c vp hu hv
    (successorDetermines (fun _ => x) r.data vp l h)
    (successorDetermines (fun _ => x) r.data vp h l)

theorem unique (r : CheckRules Γ w) (c : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (_hx : Pf Γ (named w x) T)
    (_hy : Pf Γ (named w y) T) (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) R) (96*T))
    (h : Pf Γ (tr w p (three x y v) R) T) :
    Pf Γ (eqAt w p u v) (2^251) := by
  let D := tr w p (three x y u) R :: tr w p (three x y v) R ::
    named w u :: named w v :: Force.valid w p :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ t =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ t))))
  have k : CheckRules D w := r.map i
  have b : Pf D (eqAt w p u v) (2^247+24) :=
    compare (x:=x) (y:=y) k (c.map i)
      (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply pad (b.supplyAll (e:=96*T) le_rfl ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | hz
  · exact l
  · exact pad h (by decide)
  · exact pad hu (by decide)
  · exact pad hv (by decide)
  · exact pad vp (by decide)
  · exact get hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Successor
end
