import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead

/-! # Logical closure of the substitution table at propositional gates

The two sides may be evaluated on different assignments. The row for
each immediate subformula gives an equivalence at these assignments,
and both parent laws are applied in that same context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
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
open GuardRewrite (Bi)
open Propositional (combine signed)

theorem linkage (p₁ : depth p ≤ 400) (q₁ : depth q ≤ 400)
    (left : Pf Γ (law (sat U D a s) p) d) (right : Pf Γ (law (sat U D b t) q) d)
    (w : Bi Γ p q Strong.K e) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d e+120) := by
  have a₁ := fit (p:=law (sat U D a s) p) (by simp only [law,depth_and,depth,satDepth];omega)
  have b₁ := fit (p:=law (sat U D b t) q) (by simp only [law,depth_and,depth,satDepth];omega)
  have pq := max_le (le_refl Strong.K) (fit (p:=p.imp q) (by rw [depth];omega))
  have forward := w.forward.enlarge pq le_rfl
  have backward := w.backward.enlarge pq le_rfl
  let A := sat U D a s
  let B := sat U D b t
  have lr := ap (extra A (right.right b₁)) (ap (extra A forward)
    (ap (extra A (left.left a₁)) (get (d:=0) List.mem_cons_self)))
  have rl := ap (extra B (left.right a₁)) (ap (extra B backward)
    (ap (extra B (right.left b₁)) (get (d:=0) List.mem_cons_self)))
  have l := Recognize.close ((satDepth ..).le.trans (by decide)) ((satDepth ..).le.trans (by decide)) lr
  have r := Recognize.close ((satDepth ..).le.trans (by decide)) ((satDepth ..).le.trans (by decide)) rl
  exact pad (l.andI r (fit (by simp only [depth_and,depth,satDepth];decide))) (by omega)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (aligned insert (g U) (g T) (g x) (g z) s t) 0)
    (child : Pf Γ (row insert true U T D x z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [rowMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (rowUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem paired {op : Nat} (hop : op ∈ [5,6,7,8]) {r s : HF.Formula n}
    (x : Bi Γ p q Strong.K d) (y : Bi Γ r s Strong.K d) :
    Bi Γ (combine op p r) (combine op q s) Strong.K (d+26) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl
  · exact (x.and y).pad (by omega)
  · exact (x.or y).pad (by omega)
  · exact (x.imp y).pad (by omega)
  · exact (x.iff y).pad (by omega)

variable {h w j' i' : Fin n}

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (row insert true U T D x z i i') d)
    (child₂ : Pf Γ (row insert true U T D x z j j') d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+2400) := by
  refine rowIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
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
    (child : Pf Γ (row insert true U T D x z i j) d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+2400) := by
  refine rowIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (below e u child).not) (by omega)

private theorem constantTo {v : Bool}
    (l : Pf Γ (signed v (sat U D a s)) (2^232+2048))
    (r : Pf Γ (signed v (sat U D b t)) (2^232+2048)) :
    Pf Γ ((sat U D a s).imp (sat U D b t)) (2^232+2096) := by
  let P := sat U D a s
  let Q := sat U D b t
  cases v
  · have x : Pf (P::Γ) (P.imp .bot) (2^232+2048) := extra P l
    have o := ap x (get (d:=0) List.mem_cons_self)
    apply (extra (Q.imp .bot) o).impI.classical.impI.enlarge _ (by decide)
    simp only [Strong.K,price,P,Q,depth,satDepth]
    decide
  · have x : Pf (P::Γ) Q (2^232+2048) := extra P r
    exact pad (Recognize.close ((satDepth ..).le.trans (by decide))
      ((satDepth ..).le.trans (by decide)) x) (by decide)

theorem stepConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (row insert true U T D x z a a) (2^232+2400) := by
  refine rowIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((constantTo p q).andI (constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
