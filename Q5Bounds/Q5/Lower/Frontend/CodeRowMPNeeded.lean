import Q5Bounds.Q5.Lower.Frontend.CodeRowMPPaths

/-! # Assembling the two children and the numerical implication

The last ten slots opened, newest first, are C,s,q,G,B,j,p,H,r,l.
Use the direct pair traces J(s,C)=G and J(G,q)=r for the second
header. The report detects a failed implication after both headers
have been read. The conclusion retains the original root, at slot 17.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open DecoderArithmetic (Build done)
open Recognize (child)
open private Recognize.putFive from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild
private theorem childAt {Γ : List (HF.Formula 27)} {l b : Fin 27}
    (s : Pf Γ (.mem l 21) (2^230)) (nl : Pf Γ (number l) d) (nb : Pf Γ (number b) 48)
    (t : Pf Γ (pairAt reach 17 l) (2^241)) (h : Pf Γ (pairAt head l b) 300)
    (low : d ≤ 48) :
    Pf Γ (child (lastMap ∘ site) 17 l b) (2^241+96) :=
  Recognize.putFive (pad s (by decide)) (pad nl (low.trans (by decide))) (pad nb (by decide))
    t (pad h (by decide)) ((Recognize.childDepth (lastMap ∘ site) 17 l b).trans (by decide))

private theorem children (S : Smaller) (X : Extend) :
    Pf allRows (child (lastMap ∘ site) 17 9 4) (2^241+96) ∧
    Pf allRows (child (lastMap ∘ site) 17 8 0) (2^241+96) := by
  have i := into one 1
  have j := into twoL 1
  have k := into threeL 4
  have m := into fourR 1
  have u := Force.comp k m
  have v := Force.comp j u
  have w := Force.comp i v
  have E := (arithmetic.1.map (Force.comp (into base 4) w)).data.basis.env.toEqEnv
  obtain ⟨nl,nr,_⟩ := parts base 4
  obtain ⟨_,np,lp⟩ := parts one 1
  obtain ⟨nj,nb,hl⟩ := parts twoL 1
  obtain ⟨_,nq,rq⟩ := parts threeL 4
  obtain ⟨ns,nc,hr⟩ := parts fourR 1
  have left := headAt E (numMap u nj) (numMap v np) (pairMap u hl) (pairMap u (pairMap j lp))
  have right := headAt E ns (numMap m nq) hr (pairMap m rq)
  have a := carry w (path S X 1 (.inl rfl))
  have b := carry w (path S X 0 (.inr rfl))
  rw [Children.renamePairAt] at a b
  exact ⟨childAt (carry w (S 1 (.inl rfl))) (numMap w nl) (numMap u nb) a left (by decide),
    childAt (carry w (S 0 (.inr rfl))) (numMap w nr) nc b right (by decide)⟩

def slots : Fin 21 → Fin 27 :=
  Fin.cases 0 (Fin.cases 4 (Fin.cases 8 (Fin.cases 9 lastMap)))

private theorem parsedAt (S : Smaller) (X : Extend) (R : Report) :
    Pf allRows (goal lastMap) B := by
  let no := (Recognize.rejectAt (22 : Fin 27)).imp .bot
  let q := readImp (24 : Fin 27) 0 4 20
  have deny : Pf (q.imp .bot :: no :: allRows) no 0 :=
    get (.tail _ List.mem_cons_self)
  have report : Pf (q.imp .bot :: no :: allRows) (alarm 22) (2^241) := by
    apply Deriv.weaken R
    intro u i
    rcases List.mem_cons.mp i with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have imp : Pf (no :: allRows) q (2^241+1400) := by
    have b := ap deny (promote report)
    have s : depth q ≤ 300 := readDepth ..
    apply b.impI.classical.enlarge _ (by decide)
    simp only [price,depth,Strong.K]
    omega
  have g := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4) (into fourR 1))))
  have a : Pf base (number 10) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))))
  have na : Pf allRows (number 20) 96 := numMap g a
  obtain ⟨l,r⟩ := children S X
  have w : Pf (no :: allRows) (rename slots parsed) (2^241+1472) := by
    have sm : price (rename slots parsed) ≤ Strong.K := fit (by
      rw [depth_rename]
      exact parsedDepth.trans (by decide))
    simp only [parsed,Recognize.child,readImp,Line.rename_and,Line.rename_number,
      Children.renamePairAt,Line.rename_comp,Decoder.four_map] at sm ⊢
    exact ((done (extra no l)).and ((done (extra no r)).and
      ((done (extra no na)).and (done imp)))) sm
  have u := Prepared.closeBlock (r:=17) (m:=4) (u:=parsed) (f:=slots)
    w (fit (by rw [Prepared.telescopeDepth]; have := parsedDepth; omega))
  have h : Pf (no :: allRows) (rename lastMap (Children.bindSlots 4 parsed)) (2^241+1520) := u
  exact h.impI.enlarge (max_le le_rfl ((Nat.le_add_right _ 64).trans (goalSize lastMap)))
    (by decide)

theorem needed (S : Smaller) (X : Extend) (R : Report) : Needed :=
  assemble (parsedAt S X R)

theorem mpFromArithmetic (S : Smaller) (X : Extend) (R : Report) (T : Tags) :
    Children.D branch (Recognize.twoChildren site 10 9 7) Recognize.budget :=
  numerical (needed S X R) Ring.arithmeticProof T

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
