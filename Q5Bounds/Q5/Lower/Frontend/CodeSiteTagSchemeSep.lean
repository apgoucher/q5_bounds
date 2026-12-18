import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepFilter
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # The filtered set is itself a possible answer in the rank

The filter and the original assignment remain available when the
decoder chooses y. Downward closure of the power set supplies the
new set as an admissible witness.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

theorem withLivePair (a : Ground Γ U) (hx : Pf Γ (.mem x U) 0)
    (hX : Pf Γ (.mem X U) 0) (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B, Pf Δ (.mem B (f U)) 0 → Pf Δ (ordered (f x) (f X) B) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d 10000 + 128) := by
  let P := HF.Formula.mem 0 U.succ
  let R := ordered x.succ X.succ 0
  let H := andF P R
  let Θ := H :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ (R::P::Θ) :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have i := run e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l : Pf Θ H 0 := get List.mem_cons_self
  have t := (i.inlineProof (extra P (l.right (of_decide_eq_true rfl)))).inlineProof
    (l.left (of_decide_eq_true rfl))
  have z := Row.Rejection.chooseStack a (pad hX (by decide)) hx
  exact pad (z.exE (p:=H) (q:=Q) t (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

def Separated (Γ : List (HF.Formula n)) (S : Fin 6 → Fin n) (x X p b : Fin n) : Prop :=
  Pf Γ (.mem X (S 2)) 0 ∧ Pf Γ (.mem x (S 2)) 0 ∧ Pf Γ (.mem b (S 2)) 0 ∧
  ∃ B, Pf Γ (.mem B (S 2)) 0 ∧ Pf Γ (ordered x X B) 0 ∧
    Pf Γ (Strong.law sepFilter x b (four (S 2) (S 3) p B)) 0

theorem Separated.map (w : Separated Γ S x X p b) (e : Force.extend f Γ Δ) :
    Separated Δ (f ∘ S) (f x) (f X) (f p) (f b) := by
  obtain ⟨lX,lx,lb,B,lB,o,r⟩ := w
  have z := carry e r
  have u := carry e o
  rw [Strong.renameLaw,four_map] at z
  rw [Order.renameOrdered] at u
  exact ⟨carry e lX,carry e lx,carry e lb,f B,carry e lB,u,z⟩

private theorem withFilter (a : Supplied Γ G S Λ) (paid : RawSeparate.sepF sepFilter ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (lB : Pf Γ (.mem B (S 2)) 0) (ord : Pf Γ (ordered x X B) 0)
    (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f (S 2))) 0 → Separated Δ (f ∘ S) (f x) (f X) (f p) b →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d 10000 + 128) := by
  let σ := four (S 2) (S 3) p B
  let P := Strong.law sepFilter x.succ 0 (Fin.succ ∘ σ)
  let M := HF.Formula.mem 0 (S 2).succ
  let Θ := P :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ P
  have h := sepFilterSize.trans (show 210 ≤ 1000 by decide)
  have w := Strong.separate (a.laws _ paid) h x σ
  have t : Pf Θ (Strong.law sepFilter x.succ 0
      (four (S 2).succ (S 3).succ p.succ B.succ)) 0 := by
    unfold Θ P σ
    rw [four_map]
    exact get List.mem_cons_self
  have j := Row.Unary.Lookup.subsetLive (a.ground.map i) (pad (carry i lx) (by decide))
    (sepSubset t)
  have g : Force.extend Fin.succ Γ (M::Θ) := fun _ q => .tail _ (i _ q)
  have r := carry g ord
  rw [Order.renameOrdered] at r
  have L : Pf (M::Θ) M 0 := get List.mem_cons_self
  have k := run g 0 L ⟨carry g lX,carry g lx,L,B.succ,carry g lB,r,extra M t⟩
  have a' : Pf Θ (rename Fin.succ Q) (max (d+2) 9000 + 1) := by
    apply (j.cut k).enlarge _ le_rfl
    simp only [price,depth_rename,depth,Strong.K]
    omega
  exact pad (w.exE (p:=P) (q:=Q) a'
    (room ((Strong.subsetSize h x σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem withSeparation (a : Supplied Γ G S Λ) (paid : RawSeparate.sepF sepFilter ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (sm : depth Q ≤ 2^245)
    (run : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f (S 2))) 0 → Separated Δ (f ∘ S) (f x) (f X) (f p) b →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^228)+4096) := by
  refine pad (withLivePair (d:=max d 10000 + 128) a.ground lx lX sm ?_) (by omega)
  intro m Δ f e B lB o
  refine withFilter (d:=d) (p:=f p) (a.map e) paid (carry e lX) (carry e lx)
    lB o (by rw [depth_rename]; exact sm) ?_
  intro r Θ g i b j w
  rw [Line.rename_comp]
  exact run (Force.comp e i) b j w

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
