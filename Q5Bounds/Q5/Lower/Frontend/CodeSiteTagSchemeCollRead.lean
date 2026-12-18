import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollAlign
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInspect

/-! Opening a Collection row yields the two source stack extensions and
a proof of the body there. The two coordinates are identified using
the same graph pair, so the witness and its evidence stay together. -/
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

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem useSlot {A : HF.Formula (n+1)} (h : Pf Γ (ex A) d)
    (small : depth (ex A) ≤ 4000) (goal : depth P ≤ 4000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ A 0 → Pf Δ (rename Fin.succ P) e) :
    Pf Γ P (max d e + 48) :=
  h.exE (p:=A) (q:=P) (go (Strong.bind Γ A) (get List.mem_cons_self)) (Strong.room small)
    (Strong.room goal)

private theorem useFour {A : HF.Formula (n+4)} (h : Pf Γ (ex (ex (ex (ex A)))) d)
    (small : depth A ≤ 1000) (goal : depth P ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula (n+4))},
       Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ Δ →
       Pf Δ A 0 → Pf Δ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) P) e) :
    Pf Γ P (max d e + 192) := by
  refine pad (useSlot (P:=P) (e:=e+144) h (by simp only [depth_ex];omega) (by omega) ?_) (by omega)
  intro Δ i x
  refine pad (useSlot (P:=rename Fin.succ P) (e:=e+96) x (by simp only [depth_ex];omega)
    (by rw [depth_rename];omega) ?_) (by omega)
  intro Θ k y
  refine pad (useSlot (P:=rename Fin.succ (rename Fin.succ P)) (e:=e+48) y (by simp only [depth_ex];omega)
    (by simp only [depth_rename];omega) ?_) (by omega)
  intro Ω l z
  refine pad (useSlot (P:=rename Fin.succ (rename Fin.succ (rename Fin.succ P))) (e:=e) z (by simp only [depth_ex];omega)
    (by simp only [depth_rename];omega) ?_) (by omega)
  intro Ξ m t
  simp only [Line.rename_comp]
  exact go (Force.comp (Force.comp (Force.comp i k) l) m) t

theorem openCheck (c : Pf Γ (check U D p X r) 51)
    (sm : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y z a b, Pf Δ (matrix (f U) (f D) (f p) (f X) (f r) y z a b) 0 →
        Pf Δ (rename f P) d) :
    Pf Γ P (d+300) := by
  refine pad (useFour (P:=P) (e:=d) c (by rw [matrixDepth];decide) sm ?_) (by omega)
  intro Δ i t
  exact go i 3 2 1 0 t

def Found (Γ : List (HF.Formula n)) (U D p X y z : Fin n)
    (Q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (ordered (f y) (f X) a) 0 → Pf Δ (ordered (f z) a b) 0 →
      Pf Δ (sat (f U) (f D) (f p) b) 24 → Pf Δ (rename f Q) d

private theorem useMatrix {y' z' : Fin n}
    (E : AddSeed.Env Γ) (s : Pf Γ (ordered y z r) 24)
    (row : Pf Γ (matrix U D p X r y' z' a b) 0)
    (go : Found Γ U D p X y z Q d) :
    Pf Γ Q (d+10000) := by
  have price := fit ((matrixDepth U D p X r y' z' a b).le.trans (by decide))
  unfold matrix at row price
  have k := row.right price
  have ck := fit (p:=andF (ordered y' z' r) (andF (ordered y' X a) (ordered z' a b))) (by
    simp only [depth_and,DecoderLookup.orderedDepth]; decide)
  have cj := fit (p:=andF (ordered y' X a) (ordered z' a b)) (by
    simp only [depth_and,DecoderLookup.orderedDepth]; decide)
  have j := k.right ck
  have w := align E s (k.left ck) (j.left cj) (j.right cj)
  let L := ordered y X a
  let R := ordered z a b
  have i : Force.extend id Γ (R :: L :: Γ) := Force.comp (Force.addContext Γ L) (Force.addContext _ R)
  have v := go i a b (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra R (extra L (row.left price)))
  have h := (v.inlineProof (extra L w.2)).inlineProof w.1
  rw [renameId] at h
  exact pad h (by clear * - d; omega)

theorem Found.map (h : Found Γ U D p X y z Q d) (i : Force.extend f Γ Δ) :
    Found Δ (f U) (f D) (f p) (f X) (f y) (f z) (rename f Q) d := by
  intro o Θ g j a b w u t
  rw [Line.rename_comp]
  exact h (Force.comp i j) a b w u t

theorem Rows.useEntry (h : Rows Γ U D p X R) (E : AddSeed.Env Γ)
    (s : Pf Γ (entry R y z) 0)
    (sm : depth Q ≤ 1000) (go : Found Γ U D p X y z Q d) :
    Pf Γ Q (d+11000) := by
  refine pad (useSlot (e:=d+10500) (P:=Q) (A:=andF (ordered y.succ z.succ 0) (.mem 0 R.succ)) s (of_decide_eq_true rfl) (by omega) ?_) (by omega)
  intro Δ i row
  have m : Pf Δ (.mem 0 R.succ) 24 := row.right (of_decide_eq_true rfl)
  have r := row.left (of_decide_eq_true rfl)
  have v := ap ((h.map i).atPair 0).1 m
  have sz : depth (andF (.mem 0 U.succ) (check U.succ D.succ p.succ X.succ 0)) ≤ 4000 := by
    rw [depth_and,depth,checkDepth];decide
  have a := v.right (fit sz)
  refine pad (openCheck (P:=rename Fin.succ Q) (d:=d+10000) a (by rw [depth_rename];exact sm) ?_) (by omega)
  intro k Θ g j u v a b t
  have l := carry j r
  rw [Order.renameOrdered] at l
  exact useMatrix (Unary.Lookup.envMap E (Force.comp i j)) l t (Found.map (Found.map go i) j)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
