import Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchange

/-! # Interchanging the two right summands by induction

The old graphs provide exactly the two output guards used for
successor choices. The source index can be any member of the
inductive set chosen for Separation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {x y z w a b i j t u v r s : Fin n}

private theorem start (E : Env Γ) (e : Pf Γ (empty i) 24)
    (a : Pf Γ (plus t x v) 0) : Pf Γ (common t i x v) 4170 := by
  have g : Pf Γ (AddAdvance.graph t x v) 0 := a
  have nt := g.left (show price (plus t x v) ≤ K by rw [price,Unpair.plusDepth]; decide)
  exact emit (d:=4098) (sumZero E (pad nt (by decide)) e) (pad a (by decide))
    (sumZero E (pad (plusNumber a) (by decide)) e)

private theorem advance (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (s : Pf Γ (successor i j) 24) (l : Pf Γ (plus t i u) 48)
    (g : Pf Γ (plus u x z) 48) (r : Pf Γ (plus v i z) 48) :
    Pf Γ (common t j x v) 26264 := by
  apply Values.pickSucc (e:=26216) A (pad (plusNumber l) (by decide))
    (by rw [commonDepth]; decide)
  intro m Δ f k a _ sa
  rw [commonMap]
  apply Values.pickSucc (e:=26168) (A.map k) (pad (num k (plusNumber g)) (by decide))
    (by rw [commonDepth]; decide)
  intro m' Θ h q b _ sb
  rw [commonMap]
  have o := Force.comp k q
  have ns := succMap o s
  have su := succMap q sa
  have gg := plusMap o g
  have p := advanceSum (A.map o) (pad (plusMap o l) (by decide)) ns su
  have w := advanceSum (A.map o) (pad (plusMap o r) (by decide)) ns sb
  have c := LeftProof.leftAddSmall (A.map o) (closedMap o C) (closedMap o I)
    su sb gg
  exact emit (d:=26096) (pad p (by decide)) c (pad w (by decide))

private theorem step (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (s : Pf Γ (successor i j) 24) (h : Pf Γ (point t i) 51) :
    Pf Γ (point t j) 26370 := by
  have k := into Γ t
  have p := carry k h
  rw [pointMap] at p
  have row : Pf (branch Γ t) (plus t.succ.succ 1 0) 0 := get List.mem_cons_self
  refine close (t:=t) (i:=j) (d:=26360) ?_
  refine takeSums (p:=common t.succ.succ j.succ.succ 1 0) (e:=26264)
    (atValue p row) (by rw [commonDepth]; decide) ?_
  intro m Δ f l u z a b c
  rw [commonMap]
  have g := Force.comp k l
  have ns := succMap g s
  exact advance (A.map g) (closedMap g C) (closedMap g I) ns a b c

theorem induct (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (H : Ind Γ) (t : Fin n) (ni : Pf Γ (number i) 512) : Pf Γ (point t i) 27066 := by
  have c : Values.Cases Γ (point 1 0) t 26370 := by
    refine ⟨small,?_,?_⟩
    · intro m Δ f k x h
      rw [testAt]
      have g := into Δ (f t)
      have a := start (t:=(f t).succ.succ) (x:=1) (v:=0) (i:=x.succ.succ)
        ((A.map k).map g).basis.env (carry g h) (get List.mem_cons_self)
      exact pad (close (t:=f t) (i:=x) a) (by decide)
    intro m Δ f k x y s h
    rw [testAt] at h ⊢
    exact step (A.map k) (closedMap k C) (closedMap k I) s h
  rw [← testAt]
  exact c.induct A.seed H ni

theorem derive (A : Data Γ) (C : LeftProof.Compare Γ) (I : LeftProof.AddInd Γ)
    (H : Ind Γ) : LeftProof.Exchange Γ := by
  intro m Δ f k x b i j t u v w sx si a h z
  have c := closedMap k C
  have p := induct (A.map k) c (closedMap k I) (closedMap k H) t (indexNumber a)
  exact pad (finish (A.map k) c p sx si a h z) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Interchange
end
