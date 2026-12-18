import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBook
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagOpen
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScan

/-! # From an active theory leaf to the rank's axiom checks

The site supplies the header and tables independently of the claim on
theory leaves. Open the active line, identify its root from that header
and recover a reusable check above every requested test bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach head)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open HistoryAgreement (background)
open HistoryAgreement.Graph (tagScope tagShape)
open MatrixEval.RejectPath
open private Line.rename_comp Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {G : HF.Formula 1}
  {i y σ u v h k z : Fin n}

variable {Λ : List (HF.Formula 0)}

/-- Additional closed separation and induction laws used by the
finite-table computations. -/
structure Supplied (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (Λ : List (HF.Formula 0)) : Prop extends Book Γ G s where
  laws : ∀ p ∈ Λ, Order.closed n p ∈ Γ

theorem Supplied.map (a : Supplied Γ G s Λ) (e : Force.extend g Γ Δ) :
    Supplied Δ G (g ∘ s) Λ :=
  ⟨a.toBook.map e,fun _ i => DecoderArithmetic.Values.closedMap e (a.laws _ i)⟩

def registers (X r v i y σ h k z : Fin n) (j : Fin 17) : Fin n :=
  match j.val with
  | 16 => r
  | 12 => X
  | 11 => i
  | 10 => y
  | 9 => σ
  | 7 => v
  | 6 => h
  | 5 => k
  | _ => z

def ReadAt (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {i y σ v h k z : Fin n},
    Supplied Γ G s Λ → Probe.LineData Γ (s 1) (s 5) v i h k z →
    Pf Γ (numeralF k 27) 0 → AddSeed.Pf Γ (number y) 0 → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ (pairAt head i y) 0 →
    Pf Γ (Probe.TestLaw.law TheoryCode.bad (registers (s 1) (s 5) v i y σ h k z)) 0 →
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^243+2^241+2^240)

private theorem onFields (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (nv : Pf Γ (.eq v (s 5)) 145) (ni : Pf Γ (number i) 24) (ny : Pf Γ (number y) 48)
    (live : Pf Γ (.mem σ (s 2)) 256)
    (path : Pf Γ (pairAt reach v i) 96) (line : Pf Γ (pairAt head i y) 96)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 100000) (nz : Pf Γ (number z) 0)
    (tag : Pf Γ (numeralF k 27) 24) (shape : Pf Γ (Row.Recognize.shape i h k z) 300) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244) := by
  let rows : List (HF.Formula n) :=
    [number (s 1), number (s 5), pairAt Line.requestRoot (s 1) (s 5), .eq v (s 5),
     number i, pairAt reach v i, number h, number k, number z, Row.Recognize.shape i h k z,
     numeralF k 27, number y, .mem σ (s 2), pairAt head i y]
  let Ω := rows ++ Γ
  have e : Force.extend id Γ Ω := fun _ h => List.mem_append_right _ (Force.sameContext Γ _ h)
  have row (j : Fin 14) : AddSeed.Pf Ω (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left _ (List.get_mem rows j))
  have more (j : Fin 14) : Pf Ω (rows.get j) 0 :=
    get (List.mem_append_left _ (List.get_mem rows j))
  have a : Probe.LineData Ω (s 1) (s 5) v i h k z :=
    ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩
  let r := registers (s 1) (s 5) v i y σ h k z
  let law := Probe.TestLaw.law TheoryCode.bad r
  have f := Force.addContext Ω law
  have checked := scan (f:=r) (B.basis.map e) a (B.map e).no
  have out := work (s:=s) (i:=i) (y:=y) (σ:=σ) (v:=v) (h:=h) (k:=k) (z:=z)
    (B.map (Force.comp e f)) (a.map f) (Strong.extra _ (more 10)) (AddSeed.extra _ (row 11))
    (Strong.extra _ (more 12)) (Strong.extra _ (more 13)) (get List.mem_cons_self)
  refine pad ((out.inlineProof checked).supplyAll (e:=100000) le_rfl ?_) (by decide)
  simp only [Ω,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad B.num (by decide),pad B.root (by decide),pad B.request (by decide),pad nv (by decide),
    pad ni (by decide),pad path (by decide),pad nh (by decide),nk,pad nz (by decide),
    pad shape (by decide),pad tag (by decide),pad ny (by decide),pad live (by decide),
    pad line (by decide),fun _ hu => get hu⟩

private theorem onTag (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (t : Pf Γ (Children.theoryTag i) 0)
    (w : Children.Details Γ s i y σ u v 96)
    (ni : Pf Γ (number i) 24) (ny : Pf Γ (number y) 48) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244+500) := by
  obtain ⟨left,right⟩ := B.identify w
  have live := ap (Order.AtRank.mem (k:=Strong.K) (by decide) B.basis.eq
    (Order.AtRank.refl (by decide) B.basis.eq σ) left) w.assigned
  refine openTag B.basis t ((Row.MP.satDepth ..).le.trans (by decide)) ?_
  intro m Δ f e h k z nh nk nz tag shape
  rw [Row.MP.satMap]
  have a := carry e w.path
  have b := carry e w.header
  rw [Children.renamePairAt] at a b
  exact onFields work (B.map e) (carry e right) (Row.MP.numMap e ni) (Row.MP.numMap e ny)
    (pad (carry e live) (by decide)) a b nh nk nz tag shape

private theorem onActive (work : ReadAt G Λ) (B : Supplied Γ G s Λ)
    (t : Pf Γ (Children.theoryTag i) 0) (r : Pf Γ (Children.active s i y σ) 0) :
    Pf Γ (Row.MP.sat (s 2) (s 3) y σ) (2^244+1000) := by
  obtain ⟨ni,ny⟩ := Children.numbers r
  refine pad (Children.withRow (e:=2^244+500) r
    ((Row.MP.satDepth ..).le.trans (by decide)) ?_) (by decide)
  rw [Row.MP.satMap]
  have e := Children.intoOpened Γ (Children.body s i y σ)
  have h := carry e t
  rw [Children.theoryTag,Line.rename_comp] at h
  exact onTag work (B.map e) h (Children.openedDetails Γ s i y σ)
    (Row.MP.numMap e ni) (Row.MP.numMap e ny)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
