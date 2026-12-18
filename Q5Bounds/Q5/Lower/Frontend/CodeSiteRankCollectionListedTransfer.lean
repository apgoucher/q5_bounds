import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionBoxes
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedActual
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! # Compare the two listings by moving their defining formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (done Hit Goal)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open SetArithmetic (three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (subF)
open Measure.Pinned.Signed (Scope Reading)
open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
open private GroundNaturals.emptyIncl from Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround
variable {A C D N R U V H B F J : Fin n}

def Subsets (Γ : List (HF.Formula n)) (A B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (subF (f A) X) 96 → Pf Δ (.mem X (f B)) (10*T)

private theorem below (a : Domain Γ α W M A S) (k : CheckRank.Frame Γ (α 6) (α 12))
    (s : Subsets Γ A B) (h : Pf Γ (subF (α 12) x) (T+400)) :
    Pf Γ (.mem x B) (12*T) := by
  let P := HF.Formula.mem 0 x.succ
  have i := Order.added P Γ
  have r : Hit Γ (Order.Compose.sub x (α 12)) (T+400) := ⟨h,of_decide_eq_true rfl⟩
  have low : Pf (P :: Γ.map (rename Fin.succ)) (.mem 0 (α 12).succ) (T+400+2+1) :=
    ((r.fresh.under P).ap (get (d:=0) List.mem_cons_self)).pf
  have l := CheckRank.memberIn (k.map i) (a.data.low.map i) (carry i a.rise) low
  let Q := subF A x
  have q : Pf Γ Q (T+2000) := pad ((done l).imp.all (of_decide_eq_true rfl)) (by decide)
  have j := Force.addContext Γ Q
  exact pad ((s j x (get List.mem_cons_self)).inlineProof q) (by decide)

private theorem source (a : Domain Γ α W M A S) (s : Subsets Γ A B)
    (k : Slice Γ α W M (α 6) (α 12) C N) (u : Universe Γ α U W M)
    (hz : Pf Γ (empty z) 0) :
    ∀ i, Pf Γ (.mem (three U N z i) B) (12*T) := by
  have sub : Pf Γ (subF (α 12) N) (T+400) := by
    have i := Order.added (HF.Formula.mem 0 N.succ) Γ
    have h := Listed.inside (x:=0) (d:=0) (k.map i) (get List.mem_cons_self)
    exact pad ((done h).imp.all (of_decide_eq_true rfl)) (by decide)
  have emptySub : Pf Γ (subF (α 12) z) (T+400) := by
    have h := GroundNaturals.emptyIncl (a:=z.succ) (pad (hz.subst Fin.succ) (by decide))
      (α 12).succ 0
    exact pad ((done h).all (of_decide_eq_true rfl)) (by decide)
  exact Fin.cases (below (x:=U) a k.data.low s (pad (Family.tagSubset u.law) (by decide)))
    (Fin.cases (below (x:=N) a k.data.low s sub) (Fin.cases
      (below (x:=z) a k.data.low s emptySub) (fun i => i.elim0)))

abbrev Reads : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {e H B F : Fin n}, Scope Γ e H B F (12*T) →
    ∀ (σ τ : Fin 3 → Fin n), (∀ i, Pf Γ (.mem (σ i) B) (12*T)) →
    (∀ i, Pf Γ (entry e (σ i) (τ i)) (12*T)) →
    Reading Γ (rel clause B σ) (rel clause F τ) 2200 (12*T+T)

theorem identify (read : Reads) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M (α 8) L D R)
    (hz : Pf Γ (empty z) 0) (im : Pf Γ (entry (α 5) U J) 0)
    (w : Scope Γ (α 5) H B F (10*T)) (s : Subsets Γ A B) :
    Pf Γ (entry (α 5) U V) (20*T) := by
  have links : ∀ i, Pf Γ (entry (α 5) (three U N z i) (three J R z i)) (12*T) :=
    Fin.cases (pad im (by decide)) (Fin.cases (pad (namesMove e k.namesAt l.namesAt) (by decide))
      (Fin.cases (pad (zeroMove e k.data.low hz) (by decide)) (fun i => i.elim0)))
  have lo := source a s k u hz
  have b := w.grow (d:=12*T) (by decide)
  have hi (i : Fin 3) : Pf Γ (.mem (three J R z i) F) (13*T) :=
    pad (b.tags.graph.member (links i) b.linked (lo i)) (by decide)
  have left := absolute (U:=U) (N:=N) (z:=z) (b.left.grow (by decide))
    (pad (lo 0) (by decide)) (pad (lo 1) (by decide)) (pad (lo 2) (by decide))
  have right := absolute (U:=J) (N:=R) (z:=z) (b.right.grow (by decide)) (hi 0) (hi 1) (hi 2)
  have move := read b (three U N z) (three J R z) lo links
  have start := described (U:=U) e hz k u.law
  have stop := described (U:=V) e hz l v.law
  have h := ap right.write (ap move.read (ap left.read start))
  have g := numbersAt e
  have eq := identical (J:=J) (U:=V) (N:=R) (z:=z) g (pad h (by decide)) (pad stop (by decide))
  have E := (Measure.Pinned.equalityAt (earlyTheory Ω)).map e
  exact pad (E.rewriteEntry (h:=19*T) (pad (g.eq.refl U) (by decide))
    (pad eq (by decide)) im) (by decide)

/-! # The critical listing is carried to the middle listing

The old domain supplies the image of the first listing. The two
smaller name sets come from their own regular levels. Their graph
link and the fixed empty condition identify the image uniquely. -/
private theorem refute (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M (α 8) L D R)
    (hz : Pf Γ (empty z) 0) (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (24*T) := by
  refine pad (boxes e a (d:=21*T) ?_) (by decide)
  intro m Δ f i H B F w s _
  have move := identify (J:=f J) (z:=f z) read (comp e i) (a.map i) (u.map i)
    (mapMiddle v i) (k.map i) (l.map i) (carry i hz) (carry i im) w s
  have no : Pf Δ (Force.N (entry (f (α 5)) (f U) (f V))) 0 := carry i bad
  exact pad (ap no move) (by decide)

private theorem atBoth (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M)
    (k : Slice Γ α W M (α 6) (α 12) C N) (l : Slice Γ α W M (α 8) L D R)
    (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (25*T) := by
  have r := NumberCases.obtainZero (numbersAt e).seed
  have i := Order.added (empty 0) Γ
  have t := refute (J:=J.succ) (z:=0) read boxes (comp e i) (a.map i) (u.map i)
    (mapMiddle v i) (k.map i) (l.map i) (get List.mem_cons_self) (carry i im) (carry i bad)
  exact pad (r.exE (q:=.bot) t (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem atImage (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M)
    (im : Pf Γ (entry (α 5) U J) 0)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (27*T) := by
  refine pad (withSlice (θ:=α 6) (L:=α 12) (d:=26*T) e paid u.data ?_) (by decide)
  intro m Δ f i C N k
  refine pad (withSlice (θ:=f (α 8)) (L:=f L) (d:=25*T) (comp e i) paid (mapMiddle v i).data ?_) (by decide)
  intro r Ξ g j D R l
  have p := comp i j
  exact atBoth (J:=g (f J)) read boxes (comp e p) (a.map p) (u.map p)
    (mapMiddle v p) (k.map j) l (carry p im) (carry p bad)

private theorem contradiction (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M)
    (bad : Pf Γ (Force.N (entry (α 5) U V)) 0) : Pf Γ .bot (35*T) := by
  have low : Inside Γ (targetSite α) A U T :=
    ⟨pad (CheckRank.subsetIn u.data.low a.data.low a.rise (Family.tagSubset u.law)) (by decide),
      pad u.name (by decide)⟩
  refine pad (a.withImage (d:=27*T) e low ?_) (by decide)
  intro m Δ f i J _ im _
  exact atImage (J:=J) paid read boxes (comp e i) (a.map i) (u.map i)
    (mapMiddle v i) im (carry i bad)

theorem result (paid : Payment Ω) (read : Reads) (boxes : WithScope Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M A S) (u : Universe Γ α U W M) (v : Universe Γ (middle α L) V W M) :
    Pf Γ (entry (α 5) U V) (60*T) := by
  have i := Force.addContext Γ (Force.N (entry (α 5) U V))
  have h := contradiction paid read boxes (comp e i) (a.map i) (u.map i) (mapMiddle v i)
    (get List.mem_cons_self)
  exact h.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
