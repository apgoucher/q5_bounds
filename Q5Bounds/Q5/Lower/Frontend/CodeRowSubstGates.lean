import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstBase

/-! # Reading both stacks of a simultaneous substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Row.Rejection Rejection.Probe Rejection.Probe.Logic.Special
open Rejection.Probe.Logic.Special.Alignment (bound atBound payload Application same sameMap sameIntro sameUse
  Atomic paired linkage)
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {N V h w j' i' : Fin n}

open GuardRewrite (Bi)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (aligned (g U) (g T) (g N) (g V) (g z) s t) 0)
    (child : Pf Γ (compare true U T D N V z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [compareMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (compareUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (compare true U T D N V z i i') d)
    (child₂ : Pf Γ (compare true U T D N V z j j') d) :
    Pf Γ (compare true U T D N V z a b) (max d (2^232)+2400) := by
  refine compareIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have k := paired hop (below e u child₁) (below e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q k) (by omega)

theorem stepNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (compare true U T D N V z i j) d) :
    Pf Γ (compare true U T D N V z a b) (max d (2^232)+2400) := by
  refine compareIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (below e u child).not) (by omega)

theorem stepApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b j)
    (child : Pf Γ (compare false U T D N V z i j) d) :
    Pf Γ (compare false U T D N V z a b) (max d (2^232) + 50) := by
  refine compareIntro (d:=max d (2^232)+40) ?_
  intro m Δ g e s t h
  have c := carry e child
  rw [compareMap] at c
  have w : Pf Δ (same (g T) s t (g i) (g j)) (max d 0+10) := compareUse c h
  refine pad (sameIntro (d:=max d (2^232)+20) ?_) (by omega)
  intro m' Θ g' e' u v pu pv
  obtain ⟨ls,lt,_⟩ := partsOf h
  have ee := Force.comp e e'
  have ht := carry ee terms
  rw [Line.rename_comp,SetArithmetic.two_map] at ht
  have tr := carry e' w
  rw [sameMap] at tr
  have lu := (left.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' ls) (by decide)) pu
  have rv := (right.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' lt) (by decide)) pv
  exact pad (sameUse tr lu rv) (by omega)

variable {ρ : Fin 6 → Fin n} {op : Nat}

theorem stepAtom (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two (ρ 2) (ρ 4)) Line.termsF) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (first : Pf Γ (compare false (ρ 2) (ρ 4) (ρ 3) N V z i i') d)
    (second : Pf Γ (compare false (ρ 2) (ρ 4) (ρ 3) N V z j j') d) :
    Pf Γ (compare true (ρ 2) (ρ 4) (ρ 3) N V z a b) (max d (2^232)+13500) := by
  refine compareIntro (d:=max d (2^232)+13490) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := carry e first
  have q := carry e second
  rw [compareMap] at p q
  have P := DecoderArithmetic.Values.closedMap e paid
  have tm := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tm
  have L := left.map e
  have R := right.map e
  have ls := pad l (show 48 ≤ 8192 by decide)
  have lt := pad r (show 72 ≤ 8192 by decide)
  obtain ⟨v,w⟩ := Alignment.convert (A.map e) (G.map e) P tm ls lt L.left R.left (compareUse p u)
  obtain ⟨v',w'⟩ := Alignment.convert (A.map e) (G.map e) P tm ls lt L.right R.right (compareUse q u)
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    ls lt hk L R v w v' w') (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
