import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode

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

variable {j : Nat} {h w : Fin n}

theorem withAddressUpTo (src : Pf Γ (index j i z a b) 0) (hj : j ≤ 4)
    (sq : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h r w, Address Δ j (g i) (g z) (g a) (g b) h r w →
        Pf Δ (rename g p) d) : Pf Γ p (d+200) := by
  let P := andF (pairF a.succ b.succ 0) (MP.Tag.binary j i.succ z.succ 0)
  let H := P :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ P
  have sz := indexSizeUpTo hj i z a b
  have sm : depth P ≤ 2000 := by
    rw [index,depth_ex] at sz
    unfold P
    omega
  obtain ⟨f,r,_,_⟩ := MP.parts (get (Γ:=H) (p:=P) (d:=0) List.mem_cons_self) sm
  have k : Pf H (rename Fin.succ p) (max 24 (max 24 d+48)+48) := by
    refine openCode (x:=z.succ) (y:=0) (c:=i.succ) (e:=d) (by omega) r (by rw [depth_rename];exact sq) ?_
    intro m Δ g j' h u l t o
    rw [Line.rename_comp]
    have a' : Pf Δ (pairF (g a.succ) (g b.succ) (g 0)) 24 :=
      mapPair (x:=a.succ) (y:=b.succ) (z:=0) j' f
    exact body (Force.comp e j') h u (g 0) ⟨l,t,o,a'⟩
  exact pad (src.exE k (by unfold index at sz; unfold price Strong.K;omega) (by unfold price Strong.K;omega))
    (by omega)

theorem withAddress (src : Pf Γ (index j i z a b) 0) (hj : j ≤ 1)
    (sq : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h r w, Address Δ j (g i) (g z) (g a) (g b) h r w →
        Pf Δ (rename g p) d) : Pf Γ p (d+200) :=
  withAddressUpTo src (hj.trans (by decide)) sq body

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (row insert form (g U) (g T) (g D) (g x) z a b) d) :
    Pf Γ (atIndex insert form i U T D x) (d+14) := by
  let P := index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := atIndexSize insert form i U T D x
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem Address.atCase (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row insert form U T D x z a b) d) (k : Bool) :
    Pf Γ (atIndex insert k i U T D x) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((rowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [rowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = form
  · subst k
    have w := carry E src
    rw [rowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have ne : (if k then 1 else 0) ≠ (if form then 1 else 0 : Nat) := by
      cases k <;> cases form <;> first | exact (same rfl).elim | decide
    have L := Gate.Label.ofPair C' (pad Q.label (by decide)) (pad Q.outer (by decide))
      (by split <;> decide)
    have o := L.deny (Force.sameContext Θ) ne (by split <;> decide) t'.label t'.outer
    let R := row insert k (f (g U)) (f (g T)) (f (g D)) (f (g x)) (f z') (f a') (f b')
    have sz : depth R ≤ 197 := rowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem Address.memberOf (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (row insert form U T D x z a b) d) :
    Pf Γ (member insert i U T D x) (max d (2^225)+3300) := by
  have sm := fit ((memberSize insert i U T D x).trans (by decide))
  exact pad ((q.atCase C src false).andI (q.atCase C src true) sm) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
