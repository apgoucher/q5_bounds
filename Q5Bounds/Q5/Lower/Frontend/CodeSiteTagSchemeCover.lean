import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # Applying the rank's Collection law to a filtered relation

The rows form an ambient subset of the rank. Only the parameter set
and the resulting cover have to belong to the rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}
variable {X R : Fin n}

variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem lastLaw (ps : List (HF.Formula 1))
    (small : depth (ps.foldr andF collectionF) ≤ 1024)
    (ρ : Fin 1 → Fin n) (h : Pf Γ (rename ρ (ps.foldr andF collectionF)) d) :
    Pf Γ (rename ρ collectionF) (d+24*ps.length) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih =>
    have k : price (rename ρ ((p :: ps).foldr andF collectionF)) ≤ Strong.K := by
      rw [price,depth_rename,Strong.K]
      omega
    rw [List.foldr_cons,Line.rename_and] at h k
    rw [List.foldr_cons,depth_and] at small
    rw [List.length_cons]
    exact pad (ih (by omega) (h.right k)) (by omega)

theorem collectMap (f : Fin n → Fin m) (R x b : Fin n) :
    rename f (collectOn R x b) = collectOn (f R) (f x) (f b) := by
  simp only [collectOn,rename,Line.rename_ex,Line.rename_and,Order.renameEntry]
  rfl

theorem collectSize (R x b : Fin n) : depth (collectOn R x b) ≤ 64 := by
  simp only [collectOn,depth,depth_ex,depth_and,DecoderLookup.entryDepth]
  decide

def meet (R b y : Fin n) := ex (andF (.mem 0 b.succ) (entry R.succ y.succ 0))

theorem meetMap (f : Fin n → Fin m) (R b y : Fin n) :
    rename f (meet R b y) = meet (f R) (f b) (f y) := by
  simp only [meet,Line.rename_ex,Line.rename_and,rename,Order.renameEntry]
  rfl

theorem meetSize (R b y : Fin n) : depth (meet R b y) ≤ 60 := by
  simp only [meet,depth,depth_ex,depth_and,DecoderLookup.entryDepth]
  decide

open Row.Rejection.Trail (Fits done)

theorem meetIntro (l : Pf Γ (.mem z b) 0) (r : Pf Γ (entry R y z) d) :
    Pf Γ (meet R b y) (d+48) := by
    have a : Fits Γ (meet R b y) (d+48) := by
      unfold meet
      apply Fits.some z
      rw [Line.rename_and,rename,Order.renameEntry]
      exact ((done l).and (done r)).pad (by omega)
    exact a ((meetSize ..).trans (by decide))

theorem coverIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ y, Pf Δ (.mem y (f x)) 0 → Pf Δ (meet (f R) (f b) y) d) :
    Pf Γ (collectOn R x b) (d+20) := by
  have t := go (Strong.bind Γ (.mem 0 x.succ)) 0 (get List.mem_cons_self)
  apply t.impI.allI.enlarge _ (by omega)
  have z := meetSize R.succ b.succ 0
  simp only [price,depth,Strong.K] at *
  omega

theorem withMember (h : Pf Γ (collectOn R x b) 0) (l : Pf Γ (.mem y x) 0)
    (sm : depth Q ≤ 500)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ z, Pf Δ (.mem z (f b)) 0 →
      Pf Δ (entry (f R) (f y) z) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+120) := by
  have t := (h.allE y).enlarge (max_le le_rfl (fit ((collectSize ..).trans (by decide)))) le_rfl
  change Pf Γ (rename _ (.imp (.mem 0 _) (meet R.succ b.succ 0))) 2 at t
  rw [rename,rename,meetMap] at t
  have a : Pf Γ (meet R b y) 3 := ap t l
  exact pad (Row.Unary.Alignment.takeBoth a ((meetSize R b y).trans (by decide))
    (sm.trans (by decide)) (fun i z r => go i 0 z r)) (by omega)

private def covers (R x U : Fin n) :=
  ex (andF (.mem 0 U.succ) (collectOn R.succ x.succ 0))

private theorem coversMap (f : Fin n → Fin m) (R x U : Fin n) :
    rename f (covers R x U) = covers (f R) (f x) (f U) := by
  simp only [covers,Line.rename_ex,Line.rename_and,rename,collectMap]
  rfl

private theorem coversSize (R x U : Fin n) : depth (covers R x U) ≤ 100 := by
  rw [covers,depth_ex,depth_and,depth]
  have := collectSize R.succ x.succ 0
  omega

theorem withCover (available : Available G Λ) (B : Supplied Γ G S Λ)
    (h : Pf Γ (Superhuge.subset R (S 2)) 300) (l : Pf Γ (.mem x (S 2)) 0)
    (total : Pf Γ (collectOn R x (S 2)) e) (sm : depth Q ≤ 500)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f (S 2))) 0 →
      Pf Δ (collectOn (f R) (f x) b) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (e+d+2000) := by
  have c : Pf Γ (rename (fun _ => S 2) collectionF) 704 :=
    lastLaw fixedLaws rankDepth _ (available B)
  have t := (c.allE R).enlarge (max_le le_rfl (fit (by rw [depth,depth_rename]; decide +kernel))) le_rfl
  have r : Pf Γ (.all (.imp (.mem 0 (S 2).succ) (.imp (collectOn R.succ 0 (S 2).succ)
      (covers R.succ 0 (S 2).succ)))) 707 := ap t h
  have v := (r.allE x).enlarge (max_le le_rfl (fit (by
    rw [depth,depth,depth,depth]
    have u := collectSize R.succ 0 (S 2).succ
    have := coversSize R.succ 0 (S 2).succ
    omega))) le_rfl
  rw [rename,rename,rename,collectMap,coversMap] at v
  have a : Pf Γ (covers R x (S 2)) (max 710 e+1) := ap (ap v l) total
  exact pad (Row.Unary.Alignment.takeBoth a ((coversSize R x (S 2)).trans (by decide))
    (sm.trans (by decide)) (fun i z r => go i 0 z r)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
