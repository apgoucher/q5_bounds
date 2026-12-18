import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstOn
import Q5Bounds.Q5.Lower.Frontend.CodeHeadStep

/-! # Forcing the whole history step -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
/-- A history need not have a ground representative when the rule starts.
The length bound, history and the challenge may arrive at distinct conditions. -/
def Steps (Γ : List (HF.Formula n)) (w : Site n) (p κ X R : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i s q r t, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (memAt (w.map f) q i (f κ)) 0 →
      Pf Δ (Force.valid (w.map f) r) 0 → Pf Δ (edge (w.map f) r q) 0 →
      Pf Δ (History (w.map f) r i (f X) s) 0 →
      Pf Δ (Force.valid (w.map f) t) 0 → Pf Δ (edge (w.map f) t r) 0 →
      (∀ {b} {Ξ : List (HF.Formula b)} {g : Fin m → Fin b}, Force.extend g Δ Ξ →
        ∀ v y, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) v (g t)) (2^239) →
        Pf Ξ (memAt (w.map (g ∘ f)) v y (g (f X))) d →
        Pf Ξ (Link (w.map (g ∘ f)) v (g (f R)) (g s) y) d →
        Pf Ξ .bot (max d (2^245)+2048)) →
      Pf Δ .bot (max d (2^245)+4096)

def bothF : HF.Formula 6 := andF (.mem 0 4) (entry 3 1 0)

theorem conflict (A : Foundation.Data Γ w) (o : Force.Preorder Γ w) {σ : Fin 6 → Fin n}
    (no : Pf Γ (F t w.carrier w.order σ (.imp bothF .bot)) 2)
    (v : Pf Γ (Force.valid w p) 512) (lt : Pf Γ (edge w p t) (2^239))
    (hit : Pf Γ (memAt w p (σ 0) (σ 4)) d)
    (link : Pf Γ (Link w p (σ 3) (σ 1) (σ 0)) d) :
    Pf Γ .bot (max d (2^245)+2048) := by
  unfold bothF at no
  have b := Dependent.answer (σ:=σ) A o v hit link
  exact pad (applyAt (by decide +kernel) no v lt b) (by omega)

private theorem asMember {σ : Fin 4 → Fin n}
    (l : Pf Γ (F p w.carrier w.order σ (.mem 0 3)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 3)) 0 := l

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
theorem respond (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    {σ : Fin 5 → Fin n}
    (no : Pf Γ (F t w.carrier w.order σ (.all (.imp bothF .bot))) 0)
    (v : Pf Γ (Force.valid w p) 512) (lt : Pf Γ (edge w p t) (2^239))
    (hit : Pf Γ (memAt w p y (σ 3)) d)
    (link : Pf Γ (Link w p (σ 2) (σ 0) y) d) :
    Pf Γ .bot (max d (2^245)+2048) := by
  have reject := everyAt (by decide +kernel) no y
  have use := conflict (d:=d) (t:=t) (p:=p) (σ:=Fin.cases y σ) A o reject v lt
  exact use hit link

theorem hist {σ : Fin 5 → Fin n} (v : Pf Γ (F p C D σ (seqFormula 0 1 3)) 0) :
    Pf Γ (F p C D (three (σ 0) (σ 1) (σ 3)) (seqFormula 0 1 2)) 0 := by
  rw [show seqFormula (0:Fin 5) 1 3 = rename (three 0 1 3) (seqFormula 0 1 2) by rfl] at v
  rw [reindex,SetArithmetic.three_map] at v
  exact v

theorem totalAt (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (h : Steps Γ w p κ X R d) :
    Pf Γ (F p w.carrier w.order (three R X κ) Q5Bounds.Choice.total)
      (max d (2^245)+4096+10+10+4+10+4) := by
  unfold Q5Bounds.Choice.total
  apply introEvery (by decide +kernel)
  intro m Δ f a i
  apply introAt _ (by decide +kernel)
  intro b Θ g c q vq qp iq
  apply introEvery (by decide +kernel)
  intro k Λ l j s
  apply introAt _ (by decide +kernel)
  intro u Ξ n z r vr rq sr
  apply introAt _ (by decide +kernel)
  intro t' Φ o' e t vt tr' deny
  have ce := comp z e
  have chain := comp (comp a c) (comp j ce)
  let i' := o' (n (l (g i)))
  let s' := o' (n s)
  have hs := hist (carryAt e sr)
  have hq := carryAt (comp j ce) iq
  have hm := asMember (w:=w.map (o' ∘ n ∘ l ∘ g ∘ f)) hq
  rw [GraphCollect.Assemble.Gap.Early.Index.DC.First.tr,Q5Bounds.Choice.SetForcing.Atomic.translate]
  refine h chain i' s' (o' (n (l q))) (o' r) t
    (carry (comp j ce) vq) (carry (comp j ce) qp)
    hm (carry e vr) (carry e rq) hs vt tr' ?_
  intro h' Ψ g' k' v y vv vlt hit link
  have uk := comp chain k'
  have a' := carryAt k' deny
  refine respond (y:=y) (d:=d) (A.map uk) (o.map uk) a' vv vlt ?_ ?_
  · exact hit
  · exact link

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
