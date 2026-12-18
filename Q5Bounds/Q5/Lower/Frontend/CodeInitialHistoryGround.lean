import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCandidate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundCompare
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundKeys
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixArea
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRun
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRoute

/-! # Mixing a short history at the two orders of a local failure

The record table collects the checked history before the chosen length.
Its projection includes the starting condition and supplies the selectors
used to mix. Once the candidate has been checked against both orders,
every recorded comparison can be read at the same head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Decide (carryCheck)
open SetArithmetic (rename)
open GraphKit.Orders (cutF inLevelF dep_cut dep_in)
open Greatest.Permutation (cite)
open GroundRules (Ready)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt carryHistory carryPrefix)
open HeadForcing.Dependent.Transition.Short (Read Write Cone Preserves Earlier)
open Hierarchy.FirstHead (powerLaw)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode.Common
open Power.Recode.Common.MixedHistory
open Power.Recode.Common.MixedHistory.Projected (supportRules allFees)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m}
    {θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z : Fin n}

namespace Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix

attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

theorem State.valid (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (paid : Ready Γ supportRules) : Pf Γ (Force.valid w z) (limit+2^245) := by
  have r := h.rawAt paid
  let P := Order.Compose.raw z
  let Q := inLevelF z δ₀
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have l := h.map j
  have rank := l.rankAt (get List.mem_cons_self)
  have out := (l.map k).consistent (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := cite (Q:=Force.valid w z) rank ((dep_in ..).trans (by decide))
    (of_decide_eq_true rfl) out
  exact pad (cite r ((Order.Compose.depthRaw z).trans (by decide))
    (of_decide_eq_true rfl) m) (by decide)

structure Supply (Γ : List (HF.Formula n)) (w : Site n)
    (θ t C R X F₀ B : Fin n) : Prop where
  route : Preserves Γ ⟨C,R,w.names⟩ w
  cone : Cone Γ w t F₀
  checked : Pf Γ (checkAt X F₀) 512
  write : Write Γ ⟨C,R,w.names⟩ w F₀ θ B
  paid : Ready Γ allFees
  power : Order.closed n powerLaw ∈ Γ

theorem Supply.map (u : Supply Γ w θ t C R X F₀ B) (j : Force.extend f Γ Δ) :
    Supply Δ (w.map f) (f θ) (f t) (f C) (f R) (f X) (f F₀) (f B) :=
  ⟨Preserves.map u.route j,u.cone.map j,carryCheck j u.checked,
    fun k => u.write (comp j k),u.paid.map j,DecoderArithmetic.Values.closedMap j u.power⟩

def Receive (Γ : List (HF.Formula n)) (w : Site n)
    (θ v a s F₀ B D : Fin n) (e : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z Z, Pf Δ (.mem z (f F₀)) 512 → Pf Δ (cutF z (f θ) (f v)) 512 →
      Pf Δ (checkAt Z z) 512 → Pf Δ (Link (w.map f) (f v) (f B) Z (f D)) (2^249) →
      Earlier Δ (w.map f) (f v) (f a) (f s) (f B) Z (2^249) (2^238+12) →
      Pf Δ .bot e

private theorem deliver (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (u : Supply Γ w θ t C R X F₀ B)
    (vz : Pf Γ (Force.valid w z) 512) (zf : Pf Γ (.mem z F₀) 512)
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max 2 e + 48) := by
  refine HeadForcing.withCheck (Q:=.bot) (d:=e) h.query.rules.checks z
    (of_decide_eq_true rfl) ?_
  intro m Δ f j Z ck
  have k := h.map j
  have l := u.map j
  have b := k.query
  have O : Force.Preorder Δ (w.map f) := b.zone.table.pre (f w.names)
  have valid := carryValid j vz
  have zy := GeneralMix.first k.image b.zone b.cut O k.live b.live valid k.cut k.coversAll
  have ans := earlier (A:=(⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
    b.rules O l.route b.same l.cone k.read l.write b.live b.low
    (pad b.cut.desc.pf (by decide)) b.point l.checked k.live k.start k.checked k.history k.good
    valid (carry j zf) zy (pad k.cut (by decide)) (pad ck (by decide))
    (k.table.protect b.zone.pair (k.image.covered b.zone.pair k.coversAll))
  exact go j (f z) Z (carry j zf) (pad k.cut (by decide)) (pad ck (by decide)) ans.1 ans.2

private theorem finish (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (u : Supply Γ w θ t C R X F₀ B)
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max (2^249) e + 100) := by
  have pay : Ready Γ supportRules := u.paid.restrict
    (fun _ i => .tail _ (List.mem_append_right _ i))
  let P := Force.valid w z
  let Q := HF.Formula.mem z F₀
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have st := h.map j
  have r := st.query
  have O : Force.Preorder (P :: Γ) w := r.zone.table.pre w.names
  have vz : Pf (P :: Γ) (Force.valid w z) 512 := get List.mem_cons_self
  have zy := GeneralMix.first st.image r.zone r.cut O st.live r.live vz st.cut st.coversAll
  have zf := (u.map j).cone.put vz zy
  have l := comp j k
  have out := deliver (e:=e) (h.map l) (u.map l)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (fun i => go (comp l i))
  have res := cite (Q:=.bot) zf (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  exact pad (cite (h.valid pay) (of_decide_eq_true rfl) (of_decide_eq_true rfl) res)
    (by unfold limit; omega)

theorem allocate (h : Input Γ w θ H δ₀ M t C R p D)
    (u : Supply Γ w θ t C R X F₀ B)
    (read : Read Γ ⟨C,R,w.names⟩ w F₀ θ B)
    (hi : Pf Γ (.mem i θ) 24) (ci : Pf Γ (checkAt a i) 24)
    (vv : Pf Γ (.mem v C) 512) (vp : Pf Γ (entry R v p) (2^239+18))
    (hist : Pf Γ (History ⟨C,R,w.names⟩ v a X s) (2^247))
    (good : Pf Γ (GoodAt ⟨C,R,w.names⟩ v a s X B T D) (2^247))
    (go : Receive Γ ⟨C,R,w.names⟩ θ v a s F₀ B D e) :
    Pf Γ .bot (max (2^249) e + 1200) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  refine pad (Records.withTable (d:=max (2^249) e + 650) (A:=A) u.paid (.head _)
    h.rules h.zone.un u.power i v s ?_) (by omega)
  intro m Δ f j K₀ L G tab
  have u₁ := u.map j
  refine pad (GeneralMix.withImage (d:=max (2^249) e + 300) u₁.paid (.tail _ (.head _))
    (h.map j).zone u₁.power (f C) G (f v) (f t) ?_) (by omega)
  intro o Ξ g k F E img
  have jk := comp j k
  have r := h.map jk
  refine pad (GeneralMix.withCandidate (d:=max (2^249) e + 100) (u.map jk).paid
    (.tail _ (.tail _ (.head _))) r.zone r.base (carry jk vv) E ?_) (by omega)
  intro l Λ b d z desc cz
  have all := comp jk d
  have ci' := carryCheck all ci
  have hist' := carryHistory all hist
  have good' := carryPrefix all good
  have st : State Λ (w.map (b ∘ g ∘ f)) (b (g (f θ))) (b (g (f H))) (b (g (f δ₀))) (b (g (f M)))
      (b (g (f t))) (b (g (f C))) (b (g (f R))) (b (g (f p))) (b (g (f X))) (b (g (f D)))
      (b (g (f F₀))) (b (g (f B))) (b (g (f T))) (b (g (f i))) (b (g (f a))) (b (g (f s)))
      (b (g (f v))) (b (g K₀)) (b (g L)) (b (g G)) (b F) (b E) z :=
    ⟨h.map all,Read.map read all,carry all hi,ci',carry all vv,carry all vp,
      hist',good',tab.map (comp k d),img.map d,desc,cz⟩
  exact finish st (u.map all) (fun l => go (comp all l))

end Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix

namespace GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration

variable {α : Fin 7 → Fin n} {η r x C' B' r' x' q : Fin n}

/-- Mix at each requested length in the earlier order, using the
common comparison table on the cone of the later order. -/
theorem Scope.general (c : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ (lowRule :: allFees))
    (decisionPaid : Ready Γ decisionRules) :
    General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) := by
  intro m Δ f j z p' X F R U D vz vp cut cone cx ct read write
    o Ξ g k i a seq v hi ci vv step hist good e go
  let P := cutF (g z) (g (f (α 5))) (g p')
  have lk := Force.addContext Ξ P
  have jk := comp j k
  have jkl := comp jk lk
  have p₀ : Ready (P :: Ξ) [lowRule] := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (paid.map jkl) _ (.head _)
  have hz := carry k cut
  rw [Order.Compose.renCut] at hz
  refine pad (cite (Q:=.bot) hz ((dep_cut ..).trans (by decide)) (of_decide_eq_true rfl)
    ((c.map jkl).withMixRegion (d:=max (2^249) e + 1200) p₀ ?_)) (by omega)
  intro l Λ b d H M zone incl
  have ld := comp lk d
  have kd := comp k ld
  have all := comp j kd
  have s := c.map all
  have zcut : Order.Compose.Hit Λ (cutF (b (g z)) (b (g (f (α 5)))) (b (g p'))) 24 :=
    (show Order.Compose.Hit (P :: Ξ) P 24 from
      ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩).shiftCut d
  let W : Site l := ⟨b (g (f C')),b (g (f B')),b (g (f q))⟩
  have ct' := carryCheck kd ct
  have cx' := carryCheck kd cx
  have h : GeneralMix.Input Λ W (b (g (f (α 5)))) H (b (g (f (α 6)))) M
      (b (g z)) (b (g (f C))) (b (g (f B))) (b (g p')) (b (g D)) :=
    ⟨zone,s.low,s.early,decisionSame s.early s.laws (decisionPaid.map all),
      carryValid kd vz,carryValid kd vp,⟨zone.lo,zcut,incl⟩,ct'⟩
  have u : GeneralMix.Supply Λ W (b (g (f (α 5)))) (b (g z))
      (b (g (f C))) (b (g (f B))) (b (g X)) (b (g F)) (b (g R)) :=
    ⟨s.route,cone.map kd,cx',fun i => write (comp kd i),
      (paid.map all).restrict (fun _ i => .tail _ i),PathName.pwr s.laws⟩
  exact GeneralMix.allocate h u (Read.map read kd) (carry ld hi) (carryCheck ld ci)
    (carryValid ld vv) (carryEdge ld step) (carryHistory ld hist) (carryPrefix ld good)
    (fun i => go (comp ld i))

end GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end Q5Bounds.Frontend.SetProof
end
