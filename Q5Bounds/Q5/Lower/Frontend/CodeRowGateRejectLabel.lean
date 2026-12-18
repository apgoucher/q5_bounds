import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectKey

/-! # Excluding a different parser opcode

A label records the consequence of an outer pair equation that survives
extension of the current context. This allows the decoder to open its
own existential witnesses before comparing their tags. The binary,
unary and constant cases all use the same comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

open MP (Move testPair)
open MP.Tag (cancel mapLit mapPair conflict openAtom openTag openCode tagSize unaryEq binaryEq)

structure Label (Γ : List (HF.Formula n)) (U c : Fin n) (op : Nat) : Prop where
  ctx : MP.Context Γ U
  bound : op ≤ 28
  deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ {t b : Fin m} {k : Nat}, k ≠ op → k ≤ 28 →
      Pf Δ (numeralF t k) 24 → Pf Δ (pairF t b (f c)) 24 → Pf Δ .bot (2^224+130000)

theorem Label.map (A : Label Γ U c op) (i : Force.extend f Γ Δ) : Label Δ (f U) (f c) op := by
  refine ⟨A.ctx.map i,A.bound,?_⟩
  intro m Θ g h t s k ne hk num pair
  exact A.deny (Force.comp i h) ne hk num pair

theorem Label.fresh (A : Label Γ U c op) :
    Label (Γ.map (rename Fin.succ)) U.succ c.succ op :=
  A.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

theorem Label.ofPair (A : MP.Context Γ U) (num : Pf Γ (numeralF t op) 48)
    (pair : Pf Γ (pairF t b c) 48) (bound : op ≤ 28) : Label Γ U c op := by
  refine ⟨A,bound,?_⟩
  intro m Δ f h i j k ne hk m' p'
  have eq := (cancel MP.Tag.Shell.injective (A.map h) p' (mapPair h pair)).1
  let P := numeralF (f t) op
  have C := (A.map h).map (Force.addContext Δ P)
  have clash := conflict C ne hk bound (extra P eq) (extra P m') (get List.mem_cons_self)
  exact pad (clash.inlineProof (mapLit h num)) (by decide)

theorem Key.label (A : Key Γ U D c b a op) : Label Γ U c op := by
  have bound : op ≤ 28 := by
    have w := A.op
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    omega
  refine ⟨A.ctx,bound,?_⟩
  intro m Δ f i t s k ne hk num eq
  have r := (A.map i).parse
  rw [binaryEq] at r
  refine pad (openCode (p:=.bot) (e:=2^224+125000) bound r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g j l u n h _
  have B := A.ctx.map (Force.comp i j)
  have v := (cancel MP.Tag.Shell.injective B (mapPair j eq) h).1
  exact pad (conflict B ne hk bound v (mapLit j num) n) (by decide)

theorem Label.single (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op) :
    Move Γ (tagF k c) .bot (2^224+135000) := by
  intro i j
  refine pad (Recognize.close (d:=2^224+134000) i j ?_) (by decide)
  let p := tagF k c
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  refine pad (openAtom (p:=.bot) (e:=2^224+130000) hk t j ?_) (by decide)
  intro m Δ f h l r v e
  exact A.deny (Force.comp (Force.addContext Γ p) h) ne hk v e

theorem Label.atom (A : Label Γ U c op) (hi : 4 ≤ op)
    (r : Pf Γ (rename (two D c) decoder.atomic) 72) : Pf Γ .bot (2^225) := by
  have S := Move.split (A.single 0 (by decide) (by omega))
    (Move.split (A.single 1 (by decide) (by omega))
      (Move.split (A.single 2 (by decide) (by omega)) (A.single 3 (by decide) (by omega))))
  have sz (k : Nat) (hk : k < 4) : depth (tagF k c) ≤ 830 := by
    have h := tagSize (k:=k) (by omega) c.succ 0
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    omega
  change Pf Γ (rename (two D c) (orF (tagF 0 1) (orF (tagF 1 1)
    (orF (tagF 2 1) (tagF 3 1))))) 72 at r
  simp only [Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
    tagged,Line.rename_num,Line.rename_pair] at r
  have h := S (by
    simp only [DecoderLookup.orDepth]
    have h₀ := sz 0 (by decide)
    have h₁ := sz 1 (by decide)
    have h₂ := sz 2 (by decide)
    have h₃ := sz 3 (by decide)
    omega) (of_decide_eq_true rfl)
  exact pad (ap h r) (by decide)

theorem Label.unary (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    (r : Pf Γ (rename (three D c x) (unaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [unaryEq] at r
  refine pad (openTag (p:=.bot) (e:=2^224+130000) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u
  exact A.deny h ne hk v u

theorem Label.binary (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    (r : Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [binaryEq] at r
  refine pad (openCode (p:=.bot) (e:=2^224+130000) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u t _
  exact A.deny h ne hk u t

open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

theorem Label.atomCase (A : Label Γ U c op) (hi : 4 ≤ op) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  have t := (MP.parts (get (Γ:=andF (rename (two D c) decoder.atomic) z :: Γ) (d:=0) List.mem_cons_self) i).1
  exact (A.map (Force.addContext _ _)).atom (D:=D) hi (pad t (by decide))

theorem Label.oneCase (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z
  obtain ⟨t,_,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  exact (A.map (Force.addContext _ _)).unary (D:=D) (x:=x) k hk ne (pad (MP.parts t h).2.1 (by decide))

theorem Label.pairCase (A : Label Γ U c op) (k : Nat) (hk : k ≤ 28) (ne : k ≠ op)
    {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z
  obtain ⟨t,_,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := MP.parts t h
  exact (A.map (Force.addContext _ _)).binary (D:=D) (x:=x) (y:=y) k hk ne (MP.parts p h).2.1

theorem atomCase (A : Key Γ U D c b a op) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  have w := A.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  exact A.label.atomCase (D:=D) (by omega)

theorem oneCase (A : Key Γ U D c b a op) {k : Nat} (w : k ∈ [4,9,10]) {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  have h := A.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w h
  exact A.label.oneCase (D:=D) (x:=x) k (by omega) (by omega)

theorem pairCase (A : Key Γ U D c b a op) {k : Nat} (w : k ∈ [5,6,7,8])
    (ne : k ≠ op) {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  exact A.label.pairCase (D:=D) (x:=x) (y:=y) k (by omega) ne

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
