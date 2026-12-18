import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen

/-! # All four tag obligations from a single arithmetic cancellation

The outer equation for an implication always has first coordinate
seven. The other cases use a different numeral in this position.
After opening the two existential witnesses, cancel the pair and
apply literal disjointness. Two implication tests instead give
equal payloads. Transport the output of one inner pair along that
equality, then cancel the inner pairs as well.

The arithmetic lemma is asked only about graph hypotheses in the
current context. This allows its proof to be carried out at the
smaller rank used for the arithmetic of the row.

For the arithmetic premise, square shells suffice. Split a graph
equation at the outer disjunction. In the lower branch set k = y,
giving k² ≤ z < k²+k from z = k²+x and x < k. In the upper
branch set k = x, giving k²+k ≤ z ≤ k²+k+k from z = k²+k+y
and y ≤ k. Every number guard needed here is a projection from one
of the arithmetic graphs. If k < l then k+1 ≤ l. The two monotonicity
instances for multiplication imply (k+1)² ≤ l². For the endpoint
identity use Unpair.Left.atRow at k² and k²+k, then
Unpair.advanceProduct with the sum (k²+k)+(k+1). This is the
successor of k²+k+k by Unpair.advanceSum. Hence two rows with the
same output must have equal shell index by Input.trichotomy.
The strict middle bound forces the branches to agree. Align the
square witnesses by Unpair.LeftProof.sameMul and, for the upper
branch, the first sums by sameAdd. Cancel the common summand in
the two last sums using strict increase. To derive strict increase
for a < b, use Unpair.successorBelow for a+1 ≤ b, Unpair.advanceSum
for x+(a+1) and Monotone.add to conclude x+a < x+b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

def Cancellation : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U x y u v z : Fin n}, Context Γ U →
  pairF x y z ∈ Γ → pairF u v z ∈ Γ →
  Pf Γ (.eq x u) (2^224) ∧ Pf Γ (.eq y v) (2^224)

theorem cancel (J : Cancellation) (A : Context Γ U)
    (l : Pf Γ (pairF x y z) d) (r : Pf Γ (pairF u v z) e) :
    Pf Γ (.eq x u) (max (2^224) (max d e)+8) ∧
    Pf Γ (.eq y v) (max (2^224) (max d e)+8) := by
  let L := pairF x y z
  let R := pairF u v z
  have F := A.map (Force.comp (Force.addContext Γ L) (Force.addContext (L :: Γ) R))
  obtain ⟨h,g⟩ := J (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) F
    (.tail _ List.mem_cons_self) List.mem_cons_self
  constructor
  · exact (l.cut ((extra L r).cut h)).enlarge
      (by simp only [price,depth,size]; decide) (by omega)
  · exact (l.cut ((extra L r).cut g)).enlarge
      (by simp only [price,depth,size]; decide) (by omega)

theorem misread {k : Nat} (J : Cancellation) (A : Key Γ U D c b a)
    (ne : k ≠ 7) (hk : k ≤ 28) (num : Pf Γ (numeralF t k) 24)
    (eq : Pf Γ (pairF t s c) 24) : Pf Γ .bot (2^224+130000) := by
  have u := A.parse
  rw [readEq] at u
  refine pad (openCode (p:=.bot) (e:=2^224+125000) (by decide) u
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i l r n h _
  have B := A.ctx.map i
  have j := (cancel J B (mapPair i eq) h).1
  exact pad (conflict B ne hk (by decide) j (mapLit i num) n) (by decide)

private theorem single {k : Nat} (J : Cancellation) (A : Key Γ U D c b a)
    (hk : k < 4) : Move Γ (tagF k c) .bot (2^224+135000) := by
  intro i j
  refine pad (Recognize.close (d:=2^224+134000) i j ?_) (by decide)
  let p := tagF k c
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  refine pad (openAtom (p:=.bot) (e:=2^224+130000) (by omega) t j ?_) (by decide)
  intro m Δ f h l r v e
  exact misread J (A.map (Force.comp (Force.addContext Γ p) h)) (by omega) (by omega) v e

theorem atom (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (rename (two D c) decoder.atomic) 72) : Pf Γ .bot (2^225) := by
  have S := Move.split (single (k:=0) J A (by decide)) (Move.split (single (k:=1) J A (by decide))
    (Move.split (single (k:=2) J A (by decide)) (single (k:=3) J A (by decide))))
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

theorem unary (J : Cancellation) (A : Key Γ U D c b a) {k : Nat}
    (w : k ∈ [4,9,10]) (r : Pf Γ (rename (three D c x) (unaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [unaryEq] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  refine pad (openTag (p:=.bot) (e:=2^224+130000) (by omega) r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u
  exact misread J (A.map h) (by omega) (by omega) v u

theorem incompatible (J : Cancellation) (A : Key Γ U D c b a) {k : Nat}
    (w : k ∈ [5,6,8]) (r : Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72) :
    Pf Γ .bot (2^225) := by
  rw [binaryEq] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  refine pad (openCode (p:=.bot) (e:=2^224+130000) (by omega) r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v u t _
  exact misread J (A.map h) (by omega) (by omega) u t

private theorem changeOutput (A : Context Γ U) (eq : Pf Γ (.eq s t) (2^224+8))
    (h : Pf Γ (pairF x y s) 24) : Pf Γ (pairF x y t) (2^224+2000) := by
  have r (z : Fin n) : Pf Γ (.eq z z) (2^224+13) :=
    pad (Order.AtRank.refl (by decide) A.env z) (by decide)
  have a : Order.AtRank.Agree K Γ (three x y s) (three x y t) (2^224+13) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.env eq⟩
  have l := Order.AtRank.congr A.env (pairF 0 1 2) (by rw [size]; decide) _ _ a (by decide)
  rw [Line.rename_pair,Line.rename_pair,size] at l
  exact pad (ap l h) (by decide)

private theorem same (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (readImp D c x y) 72) :
    Pf Γ (andF (.eq x b) (.eq y a)) (2^225-32) := by
  rw [readEq] at r
  refine pad (openCode (e:=2^224+5000) (p:=andF (.eq x b) (.eq y a)) (by decide)
    r (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h l v _ ov iv
  have t := (A.map h).parse
  rw [readEq] at t
  rw [Line.rename_and,rename,rename]
  refine pad (openCode (e:=2^224+4000) (p:=andF (.eq (f x) (f b)) (.eq (f y) (f a)))
    (by decide) t (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g i w u _ ou iu
  have B := A.ctx.map (Force.comp h i)
  have j := (cancel J B (mapPair i ov) ou).2
  have q := changeOutput B j (mapPair i iv)
  obtain ⟨left,right⟩ := cancel J B q iu
  rw [Line.rename_and,rename,rename]
  exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)

theorem unique (J : Cancellation) (A : Key Γ U D c b a)
    (r : Pf Γ (readImp D c x y) 72) :
    Pf Γ (.eq x b) (2^225) ∧ Pf Γ (.eq y a) (2^225) := by
  have w := same J A r
  exact ⟨pad (w.left (of_decide_eq_true rfl)) (by decide),
    pad (w.right (of_decide_eq_true rfl)) (by decide)⟩

theorem tags (J : Cancellation) : Tags :=
  ⟨fun a h => atom J a h, fun a w h => unary J a w h,
    fun a w h => incompatible J a w h, fun a h => unique J a h⟩

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
