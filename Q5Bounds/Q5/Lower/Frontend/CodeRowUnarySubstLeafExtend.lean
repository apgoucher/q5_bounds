import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafRetain

/-! # Appending a justified pair to a vector lookup history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem historyIntro (g y : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m},
      Force.extend l Γ Δ → ∀ c i, Pf Δ (number c) 0 → Pf Δ (number i) 0 →
      Pf Δ (entry (l g) c i) 0 → Pf Δ (whyF (l g) c i (l y)) d) :
    Pf Γ (history g y) (d+14) := by
  let P := number (0 : Fin (n+1))
  let Q := number (0 : Fin (n+2))
  let R := entry g.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have nc := Strong.raise Q (p:=P) (Γ:=H) (get (d:=0) List.mem_cons_self)
  unfold P at nc
  rw [Line.rename_number] at nc
  have u := body j 1 0 (extra R nc)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done u).imp.imp.all.imp.all ((historySize g y).trans (by decide))

theorem emptyHistory (y : Fin n) (h : Pf Γ (empty z) 0) :
    Pf Γ (history z y) 3000 := by
  refine pad (historyIntro (d:=1000) z y ?_) (by decide)
  intro m Δ l e b t _ _ w
  refine pad (Lookup.openEntry (P:=whyF (l z) b t (l y)) (d:=60) w
    ((whySize ..).trans (by decide)) ?_) (by decide)
  intro j Θ u j' q _ k
  have v : Pf Θ (empty (u (l z))) 0 := carry (Force.comp e j') h
  have r : Pf Θ ((HF.Formula.mem q (u (l z))).imp .bot) 2 :=
    (v.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  rw [whyMap]
  let B := whyF (u (l z)) (u b) (u t) (u (l y))
  have c := (extra (B.imp .bot) (ap r k)).impI.classical
  apply c.enlarge _ (by decide)
  have sz : depth B ≤ 167 := whySize (u (l z)) (u b) (u t) (u (l y))
  simp only [price,Strong.K,depth,max_le_iff]
  omega

private theorem byEquality (E : AddSeed.Env Γ) (same : Pf Γ (andF (.eq s c) (.eq t i)) 0)
    (h : Pf Γ (whyF g c i y) 3000) : Pf Γ (whyF g s t y) 6000 := by
  have l := same.left (of_decide_eq_true rfl)
  have r := same.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have refl (i : Fin n) : Pf Γ (.eq i i) 29 :=
    pad (Order.AtRank.refl (by decide) q i) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (four g c i y) (four g s t y) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl g,refl g⟩
    · exact ⟨Order.AtRank.symm (by decide) q l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) q r,pad r (by decide)⟩
    · exact ⟨refl y,refl y⟩
  have sz := whySize (0 : Fin 4) 1 2 3
  have u := Order.AtRank.congr q (whyF 0 1 2 3) (by unfold Strong.K; omega) _ _ m (by decide)
  rw [whyMap,whyMap] at u
  exact pad (ap u h) (by omega)

private theorem select (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered c i p) 0) (cert : Pf Γ (history g y) 3000)
    (w : Pf Γ (whyF v c i y) 3000) (ns : Pf Γ (number s) 0)
    (nt : Pf Γ (number t) 0) (z : Pf Γ (entry v s t) 0) :
    Pf Γ (whyF v s t y) 20000 := by
  let W := entry g s t
  let R := andF (.eq s c) (.eq t i)
  let D := orF W R
  have sz : depth D ≤ 30 := by
    simp only [D,W,R,DecoderLookup.orDepth,depth_and,depth,DecoderLookup.entryDepth]
    decide
  have sp : price (DecoderLookup.iffF (entry v s t) D) ≤ Strong.K := by
    refine fit ?_
    rw [DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega
  have f : Pf Γ D 9025 := ap ((Lookup.row E k o s t).left sp) z
  refine pad ((casesAt (Γ:=D::Γ) (P:=W) (R:=R) (Q:=whyF v s t y)
    (d:=6100) (get List.mem_cons_self) (sz.trans (by decide))
    (room ((whySize ..).trans (by decide))) ?_ ?_).inlineProof f) (by decide)
  · have u := whyAt (extra W (extra D cert)) (pad (extra W (extra D ns)) (by decide))
      (pad (extra W (extra D nt)) (by decide)) (get (d:=0) List.mem_cons_self)
    exact pad (keep (extra W (extra D k)) u) (by decide)
  · exact pad (byEquality ((E.push D).push R) (get List.mem_cons_self)
      (extra R (extra D w))) (by decide)

theorem adjoin (E : AddSeed.Env Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (u : Pf Γ (history g y) 3000) (r : Pf Γ (whyF g c i y) 2000) :
    Pf Γ (getF c i y) 40000 := by
  refine extendGraph (P:=getF c i y) (d:=30000) paid E g c i
    ((getSize ..).trans (by decide)) ?_
  intro m Δ l j p v o k
  have z := carry j r
  rw [whyMap] at z
  have b := pad (keep k z) (show max 2000 1200+3 ≤ 3000 by decide)
  have h : Pf Δ (history v (l y)) 20014 := by
    apply historyIntro
    intro m' Θ l' e s t ns nt ent
    have kk := carry e k
    rw [insertMap] at kk
    have oo := carry e o
    rw [Order.renameOrdered] at oo
    have bb := carry e b
    rw [whyMap] at bb
    have uu := carry (Force.comp j e) u
    rw [historyMap] at uu
    exact select (envMap E (Force.comp j e)) kk oo uu bb ns nt ent
  rw [getMap]
  exact pad (getWrite h (newest (envMap E j).toEqEnv k o)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
