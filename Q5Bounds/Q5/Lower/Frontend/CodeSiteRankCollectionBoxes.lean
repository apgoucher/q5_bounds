import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFlags
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLate

/-! # One pair of graph-linked ranks for the signed computations

The rank containing the old name set also contains each relation used
by its membership tables. Move the closure law for this rank, leaving
the quantifiers in that law bound, before building the target room. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

def WithScope (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}, Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M L S}, Domain Γ α W M L S → ∀ {d : Nat},
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H U V, Signed.Scope Δ (f (α 5)) H U V (10*T) →
      (∀ {l} {Θ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Θ →
        ∀ X, Pf Θ (Relations.subF (g (f L)) X) 96 → Pf Θ (.mem X (g U)) (10*T)) →
      Pf Δ (.mem (f S) H) (10*T) → Pf Δ .bot d) →
    Pf Γ .bot (max d (18*T)+2*T)

theorem WithScope.boxes (h : WithScope Ω) : Boxes Ω := by
  intro n Γ α e W M L S a d go
  refine h e a ?_
  intro m Δ f i H U V src _ ls
  exact go i H src.tags ls

private theorem tagsWide (b : Signed.Tags Γ e H (8*T)) : Signed.Tags Γ e H (10*T) := by
  obtain ⟨y,hy⟩ := b.witness
  have le : 8*T ≤ 10*T := by decide
  refine ⟨b.graph,b.box.grow le,by decide,b.pair,⟨y,pad hy le⟩,pad b.down le,?_⟩
  intro j
  obtain ⟨i,k,lo,edge,src,dst⟩ := b.bits j
  exact ⟨i,k,pad lo le,pad edge le,pad src le,pad dst le⟩

private theorem closedTarget (a : Levels Γ e L H U V) (b : Signed.Tags Γ e H (8*T)) :
    Signed.Absolute.Box Γ V (10*T) := by
  have i : Force.extend id Γ Γ := by intro v hv; rwa [renameId]
  have uv : Pf Γ (entry e U V) (8*T) := pad a.linked (by decide)
  obtain ⟨_,_,test,_⟩ := b.tableTests
  have out : Pf Γ (closedF V) (8*T+(122+2*2^16)) :=
    test i (d:=8*T) (x:=U) (x':=V) (y:=U) (y':=V) (z:=U) (z':=V) (w:=U) (w':=V)
      le_rfl (pad a.small (by decide)) uv uv uv uv (pad a.left.ok (by decide))
  exact ⟨a.box.eqs,pad out (by decide),by decide⟩

theorem Levels.toScope (b : Levels Γ e L H U V) (p : GroundRules.Ready Γ rules)
    (tags : Signed.Tags Γ e H (8*T)) : Signed.Scope Γ e H U V (10*T) := by
  refine ⟨tagsWide tags,b.left.grow (by decide),closedTarget b tags,
    pad b.linked (by decide),pad b.small (by decide),by decide,p,?_⟩
  intro m Δ f j X h
  exact pad (b.subs j X h) (by decide)

private theorem oldSubset (a : Domain Γ α W M L S) : Pf Γ (Relations.subF L S) (2*T) := by
  let j := Order.added (.mem 0 S.succ) Γ
  have p := inside (x:=0) (a.map j) (get (d:=0) List.mem_cons_self)
  have q : Goal Γ (Relations.subF L S) (max 0 T + 300 + 2 + 4) := (done p).imp.all
  exact pad (q (of_decide_eq_true rfl)) (by decide)

theorem Levels.names (b : Levels Γ e L H U V) (a : Domain Γ α W M L S) :
    Pf Γ (.mem S H) (10*T) := by
  let i := Force.addContext Γ (Relations.subF L S)
  have z : Pf (Relations.subF L S :: Γ) (.mem S U) T :=
    b.lift i S (get List.mem_cons_self)
  have t := (b.box.push (Relations.subF L S)).below (Order.extra _ b.small) z
  exact pad (t.inlineProof (oldSubset a)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
