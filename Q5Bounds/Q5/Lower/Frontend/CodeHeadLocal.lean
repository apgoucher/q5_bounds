import Q5Bounds.Q5.Lower.Frontend.CodeHeadSequence

/-! # Local transitions and sequence elimination -/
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

open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-- It suffices to give a step for an arbitrary length and history
at one condition. In particular this interface hides the distinct
refinements introduced by the two implications in the DC axiom. -/
theorem Steps.ofLocal (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (hp : Pf Γ (Force.valid w p) 512)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i s t, Pf Δ (Force.valid (w.map f) t) 0 → Pf Δ (edge (w.map f) t (f p)) (2^239) →
        Pf Δ (memAt (w.map f) t i (f κ)) (2^245) →
        Pf Δ (History (w.map f) t i (f X) s) (2^245) →
        (∀ {b} {Ξ : List (HF.Formula b)} {g : Fin m → Fin b}, Force.extend g Δ Ξ →
          ∀ v y, Pf Ξ (Force.valid (w.map (g ∘ f)) v) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) v (g t)) (2^239) →
          Pf Ξ (memAt (w.map (g ∘ f)) v y (g (f X))) d →
          Pf Ξ (Link (w.map (g ∘ f)) v (g (f R)) (g s) y) d →
          Pf Ξ .bot (max d (2^245)+2048)) →
        Pf Δ .bot (max d (2^245)+4096)) :
    Steps Γ w p κ X R d := by
  intro m Δ f i j s q r t vq qp ij vr rq hist vt rt
  have o := O.map i
  have a := pad vq (by decide : 0 ≤ 512)
  have b := pad vr (by decide : 0 ≤ 512)
  have c := pad vt (by decide : 0 ≤ 512)
  have tq := chainJoin o a b c rt rq
  have tp := chainJoin o (carryValid i hp) a c tq qp
  have now := lower (A.map i) a c tq ij
  have seq := descend (a:=seqFormula (0:Fin 3) 1 2) o .arrow (by decide +kernel) b c
    (pad rt (by decide)) hist
  exact step i j s t vt (pad tp (by decide)) (pad now (by decide)) (pad seq (by decide +kernel))

/-- From a live first value obtain the non-emptiness premise of DC. -/
theorem start (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (memAt w p y X) d) (κ : Fin n) :
    Pf Γ (F p w.carrier w.order (three X X κ) nonemptyF) (max d (2^244)+12+10) := by
  apply introAt _ (by decide +kernel)
  intro m Δ f i q vq qp no
  have a := lower (A.map i) (carryValid i vp) (pad vq (by decide)) qp (carryMem i h)
  have reject := everyAt (by decide +kernel) no (f y)
  have ne := applyAt (a:=.mem (0:Fin 4) 2) (b:=.bot)
    (by decide +kernel) reject vq (ap ((o.map i).refl q) vq) a
  exact pad ne
    (by unfold Force.T; omega)

/-- Eliminate the negative encoding of a conjunction. The first proof
is brought down to the condition where the second proof was delivered. -/
theorem openBoth {a b : HF.Formula k}
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (g : Guarded a) (sz : depth (andF a b) ≤ 140)
    (yes : Pf Γ (F p w.carrier w.order σ (andF a b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have ha : depth a ≤ 140 := by rw [depth_and] at sz; omega
  have hb : depth b ≤ 139 := by rw [depth_and] at sz; omega
  have k : Pf Γ (F p w.carrier w.order σ (.imp a (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp ar
    apply introAt _ (by simp only [depth]; omega)
    intro k Ξ l j q vq qr bq
    have z := comp i j
    have h := o.map z
    have u := pad (carry j vr) (by decide : 0 ≤ 512)
    have v := pad vq (by decide : 0 ≤ 512)
    have qp := chainJoin h (carryValid z vp) u v qr (carry j rp)
    have aq := descend h g ha u v (pad qr (by decide)) (carryAt j ar)
    exact go z q vq (pad qp (by decide)) (pad aq (by omega)) bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp a (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

private theorem indexMember {σ : Fin 4 → Fin n}
    (mem : Pf Γ (memAt w p i (σ 3)) d) :
    Pf Γ (F p w.carrier w.order (Fin.cases i σ) (.mem 0 4)) d := mem

/-- Slots are the value, the preceding history, the index, the whole
sequence, the transition relation, the value set and the length. -/
def atIndex : HF.Formula 7 :=
  let ext : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  andF (seqFormula 1 2 5) (andF ext (andF (entry 3 2 0) (entry 4 1 0)))

def nextLaw : HF.Formula 4 :=
  .all (.imp (.mem 0 4) (ex (ex atIndex)))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem parts (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (run : Pf Γ (Run w p κ X R u) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (History (w.map f) q (f κ) (f X) (f u)) (2^240) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ Fin.cases u (three R X κ)) nextLaw) 0 →
        Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  unfold Run at run
  refine openBoth (k:=4) (a:=seqFormula (0:Fin 4) 3 2) (b:=nextLaw) (σ:=fun j => Fin.cases u (three R X κ) j)
    o vp .arrow (by decide +kernel) run ?_
  intro m Δ f i q vq qp sq law
  rw [show seqFormula (0:Fin 4) 3 2 = rename (three 0 3 2) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at sq
  exact go i q vq qp sq law
/-- Read a history and a value of the same sequence at a chosen index.
The earlier history and the later value can arrive at different stages. -/
theorem readIndex {σ : Fin 4 → Fin n}
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (F p w.carrier w.order σ nextLaw) d)
    (mem : Pf Γ (memAt w p i (σ 3)) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q s y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order)
          (Fin.cases y (Fin.cases s (f ∘ Fin.cases i σ))) atIndex) 0 → Pf Δ .bot l) :
    Pf Γ .bot (max (max d e) (max (2^239) l)+48) := by
  unfold nextLaw at law
  have h := everyAt (by decide +kernel) law i
  have hn := applyAt (by decide +kernel) h vp (ap (o.refl p) vp) (indexMember (σ:=σ) mem)
  refine pad (openEx (e:=max (2^239) l+19) o vp (by decide +kernel) hn ?_) (by omega)
  intro m Δ f j r s vr rp ryes
  have v := pad vr (by decide : 0 ≤ 512)
  refine pad (openEx (e:=l) (o.map j) v (by decide +kernel) ryes ?_) (by omega)
  intro m' Ξ g k q y vq qr h
  have jk := comp j k
  have qp := chainJoin (o.map jk) (carryValid jk vp) (carry k v)
    (pad vq (by decide)) qr (carry k rp)
  have eq : g ∘ Fin.cases s (f ∘ Fin.cases i σ) =
      Fin.cases (g s) ((g ∘ f) ∘ Fin.cases i σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at h
  exact go jk q (g s) y vq (pad qp (by decide)) h

end Dependent
end Q5Bounds.Frontend.SetProof.HeadForcing
end
