import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSimplify
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompare

/-! # A functional trace with a fixed zero reflects inhabitedness

The argument only needs the edge at the empty set and functionality.
Any purported hit on that set gives a second value for the same input,
so functionality and equality transport put the seed into the empty set. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

open Superhuge (notF)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {z : Fin n}

private theorem noHit (eq : Order.EqEnv Γ) (zero : Pr Γ (empty z) 0)
    (fn : Pr Γ (functional J) 0) (self : Pr Γ (entry J z z) 0) :
    Pr Γ (notF (hit J s z)) 100 := by
  let P := hit J s z
  let A := andF (entry J.succ z.succ 0) (.mem s.succ 0)
  let Δ := A :: (P :: Γ).map (rename Fin.succ)
  have openHit : Pr (P :: Γ) (ex A) 0 := take List.mem_cons_self
  have i := Force.comp (Force.addContext Γ P) (Order.added A (P :: Γ))
  have found : Pr Δ A 0 := take List.mem_cons_self
  have e := eq.map i
  have fn' : Pr Δ (functional J.succ) 0 := move i fn
  have use : Pr Δ (.imp (entry J.succ z.succ 0)
      (.imp (entry J.succ z.succ z.succ) (.eq 0 z.succ))) 6 :=
    specialize (specialize (specialize fn' z.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) z.succ (of_decide_eq_true rfl)
  have same := ap (ap use (found.left (of_decide_eq_true rfl))) (move i self)
  have r := Order.AtRank.refl (k:=Measure.R) (by decide) e s.succ
  have mem := ap (Order.AtRank.mem (by decide) e r same) (found.right (of_decide_eq_true rfl))
  have zero' : Pr Δ (empty z.succ) 0 := move i zero
  have none : Pr Δ (.imp (.mem s.succ z.succ) .bot) 2 :=
    specialize zero' s.succ (of_decide_eq_true rfl)
  have bad := openHit.exE (q:=.bot) (ap none mem)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact bad.impI.enlarge (of_decide_eq_true rfl) (by decide)

open private Measure.Seed.emptyEqual from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSimplify

private theorem transferAt (eq : Order.EqEnv Γ)
    (same : Pr Γ (.eq x z) 68) (v : Pr Γ (hit J s x) 0) : Pr Γ (hit J s z) 546 := by
  have agree : Order.AtRank.Agree Measure.R Γ (three J s x) (three J s z) 73 := by
    have a := pad (Order.AtRank.refl (k:=Measure.R) (by decide) eq J) (by decide : 2 ≤ 73)
    have b := pad (Order.AtRank.refl (k:=Measure.R) (by decide) eq s) (by decide : 2 ≤ 73)
    exact Fin.cases ⟨a,a⟩ (Fin.cases ⟨b,b⟩ (fun _ =>
      ⟨pad same (by decide),Order.AtRank.symm (by decide) eq same⟩))
  have t := Order.AtRank.congr (k:=Measure.R) (d:=73) eq hitF (by decide +kernel)
    (three J s x) (three J s z) agree (by decide)
  have c : Pr Γ ((hit J s x).imp (hit J s z)) 545 := pad t (by decide +kernel)
  exact ap c v

private theorem conflict (eq : Order.EqEnv Γ)
    (ext : closed n GroundMatrix.Equality.extF ∈ Γ)
    (zero : Pr Γ (empty z) 24) (miss : Pr Γ (notF (hit J s z)) 100)
    (v : Pr Γ (hit J s x) 0) (no : Pr Γ (notF (inhabited x)) 0) : Pr Γ .bot 547 := by
  have vacant : Pr Γ (empty x) 24 := no.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have e := Measure.Seed.emptyEqual ext vacant zero
  exact ap miss (transferAt eq e v)

private theorem transferHit (eq : Order.EqEnv Γ)
    (ext : closed n GroundMatrix.Equality.extF ∈ Γ)
    (zero : Pr Γ (empty z) 0) (fn : Pr Γ (functional J) 0)
    (self : Pr Γ (entry J z z) 0) (s D : Fin n) :
    Pr Γ (reflects D J s) 570 := by
  let Δ := notF (inhabited 0) :: hit J.succ s.succ 0 :: subset 0 D.succ ::
    Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ m => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
  have miss := move i (noHit (s:=s) eq zero fn self)
  rw [notF,rename,mapHit,rename] at miss
  have bad := conflict (x:=0) (z:=z.succ) (s:=s.succ) (J:=J.succ)
    (eq.map i) (i _ ext) (pad (move i zero) (by decide)) miss
    (take (.tail _ List.mem_cons_self)) (take List.mem_cons_self)
  apply (bad.impI.classical.impI.impI.allI (Δ:=Γ)).enlarge _ (by decide)
  simp only [price,depth,subset,inhabited,notF,GraphKit.depth_ex,hit,GraphKit.depth_rename,Measure.R]
  decide +kernel

private def tests : List (HF.Formula 8) :=
  [closed 8 Order.eqRefl, closed 8 Order.eqSymm, closed 8 Order.eqTrans, closed 8 Order.eqMem,
    closed 8 GroundMatrix.Equality.extF, empty 0, functional 6, entry 6 0 0]

private theorem reflect : Pr tests (reflects 5 6 7) 570 := by
  have eq : Order.EqEnv tests :=
    ⟨List.get_mem tests (0 : Fin 8),List.get_mem tests (1 : Fin 8),
      List.get_mem tests (2 : Fin 8),List.get_mem tests (3 : Fin 8)⟩
  exact transferHit (J:=6) (z:=0) eq (List.get_mem tests (4 : Fin 8))
    (take (List.get_mem tests (5 : Fin 8))) (take (List.get_mem tests (6 : Fin 8)))
    (take (List.get_mem tests (7 : Fin 8))) 7 5

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] tr

private theorem closedAt {r : Nat} {σ : Fin r → Fin n} {q : HF.Formula 0}
    (t : Pf Γ (tr w p Fin.elim0 q) h) : Pf Γ (tr w p σ (closed r q)) h := by
  rw [closed,Force.trRename,show σ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun j => j.elim0)]
  exact t

theorem reflectsZero (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (nz : Pf Γ (Force.named w z) T)
    (zero : Pf Γ (tr w p (fun _ => z) (empty (0 : Fin 1))) h)
    (fn : Pf Γ (tr w p (fun _ => ρ 5) (functional (0 : Fin 1))) h)
    (self : Pf Γ (tr w p (two (ρ 5) z) (entry 0 1 1)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p ρ (reflects 4 5 6)) (h+11400) := by
  let σ : Fin 8 → Fin n := Fin.cases z ρ
  have lifted : σ ∘ Fin.succ = ρ := rfl
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nz names⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · exact closedAt eq.ext
    · rw [show empty (0 : Fin 8) = rename (fun _ => 0) (empty (0 : Fin 1)) from rfl,
        Force.trRename]
      exact zero
    · rw [show functional (6 : Fin 8) = rename (fun _ => 6) (functional (0 : Fin 1))
          from rfl,Force.trRename]
      exact fn
    · rw [show entry (6 : Fin 8) 0 0 = rename (two 6 0) (entry 0 1 1) from rfl,
        Force.trRename,SetArithmetic.two_map]
      exact self
  have out := env.force reflect le_rfl small laws room
  rw [show reflects (5 : Fin 8) 6 7 = rename Fin.succ (reflects (4 : Fin 7) 5 6) from rfl,
    Force.trRename,lifted] at out
  exact out

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

