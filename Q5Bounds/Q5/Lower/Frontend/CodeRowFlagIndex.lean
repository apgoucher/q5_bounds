import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
/-! # Opening the native address comparison

An address is J(0,J(a,J(0,0))). Keep the three witnesses for zero
distinct. Only the variable at the middle pair needs congruence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

structure IndexRows (Γ : List (HF.Formula n)) (a l o i j p t z : Fin n)
    (d : Nat := 0) : Prop where
  na : Pf Γ (number a) d
  nl : Pf Γ (number l) d
  no : Pf Γ (number o) d
  ni : Pf Γ (number i) d
  nj : Pf Γ (number j) d
  np : Pf Γ (number p) d
  nt : Pf Γ (number t) d
  nz : Pf Γ (number z) d
  eo : Pf Γ (numeralF o 0) d
  ei : Pf Γ (numeralF i 0) d
  ej : Pf Γ (numeralF j 0) d
  first : Pf Γ (pairF i j p) d
  middle : Pf Γ (pairF a p t) d
  last : Pf Γ (pairF o t z) d
  lt : Pf Γ (.mem z l) d

open Source.Forcing.Arithmetic.Test.Definable (addr)

theorem closePairs (A : Base Γ) (eo : Pf Γ (numeralF o 0) d)
    (ei : Pf Γ (numeralF i 0) d) (ej : Pf Γ (numeralF j 0) d)
    (first : Pf Γ (pairF i j p) d) (middle : Pf Γ (pairF a p t) d)
    (last : Pf Γ (pairF o t z) d) (lt : Pf Γ (.mem z l) d) :
    Pf Γ (DecoderArithmetic.Path.bound a l) (d+400) := by
  let ρ := two a l
  have va : Trace Γ ρ Strong.K (d+2) (.var 0) a :=
    .var 0 (pad (Order.AtRank.refl (by decide) A.eq a) (by omega))
  have vl : Trace Γ ρ Strong.K (d+2) (.var 1) l :=
    .var 1 (pad (Order.AtRank.refl (by decide) A.eq l) (by omega))
  have u : Trace Γ ρ Strong.K (d+2) (addr 0) z :=
    .pair (.lit 0 (pad eo (by omega)))
      (.pair va (.pair (.lit 0 (pad ei (by omega))) (.lit 0 (pad ej (by omega)))
        (pad first (by omega))) (pad middle (by omega))) (pad last (by omega))
  exact pad (u.less vl (pad lt (by omega)) (Strong.fit ((small a l).trans (by decide))))
    (Nat.add_le_add_left (by decide : 2+288 ≤ 400) d)

private theorem arg (A : Base Γ) (q : Pf Γ (.eq x a) 24)
    (g : Pf Γ (pairF x p t) 48) : Pf Γ (pairF a p t) 2048 := by
  have he : Order.AtRank.Agree Strong.K Γ (three x p t) (three a p t) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad q (by decide), Order.AtRank.symm (by decide) A.eq q⟩
    · have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq p
      exact ⟨pad r (by decide),pad r (by decide)⟩
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq t
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have u := Order.AtRank.congr A.eq (pairF 0 1 2) (by rw [Commutative.pairDepth]; decide)
    _ _ he (by decide)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at u
  exact pad (Strong.ap u g) (by decide)

private theorem zeroGuard (A : Base Γ) (u : Pf Γ (numeralF x 0) d) :
    Pf Γ (number x) (d+184) := by
  rw [numeralF] at u
  let P := empty x
  have E := (A.map (Force.addContext Γ P)).facts.data.basis.env
  have h := Commutative.emptyNumber (i:=x) E (AddSeed.get List.mem_cons_self)
  exact (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u

private theorem guardPair (u : Pf Γ (pairF x y z) d) :
    Pf Γ (number z) (d+2048) := by
  have h := MP.Witness.Reach.Grow.outputGuard (x:=x) (y:=y) (z:=z)
    (Γ:=pairF x y z :: Γ) (AddSeed.get List.mem_cons_self)
  exact (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u

open private SetProof.renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private def Defs (Γ : List (HF.Formula n)) (d : Nat) (Δ : List (HF.Formula n)) : Prop :=
  ∀ P ∈ Δ, Pf Γ P d

private theorem more {T : List (HF.Formula n)} (pr : Pf Γ Q d) (r : Defs Γ d T) :
    Defs Γ d (Q :: T) := by
  intro P h
  rcases List.mem_cons.mp h with rfl | h
  · exact pr
  exact r P h

private theorem assumeRows (r : IndexRows Γ a l o i j p t z d)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      IndexRows Θ a l o i j p t z → Pf Θ Q h) : Pf Γ Q (d+h) := by
  let xs : List (HF.Formula n) :=
    [number a,number l,number o,number i,number j,number p,number t,number z,
     numeralF o 0,numeralF i 0,numeralF j 0,pairF i j p,pairF a p t,pairF o t z,.mem z l]
  let Θ := xs ++ Γ
  have c : Force.extend id Γ Θ := by
    intro p hp
    rw [SetProof.renameId]
    exact List.mem_append_right _ hp
  have args : IndexRows Θ a l o i j p t z := by
    have g : ∀ i : Fin 15, Pf Θ (xs.get i) 0 :=
      fun i => get (List.mem_append_left _ (List.get_mem xs i))
    exact ⟨g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9,g 10,g 11,g 12,g 13,g 14⟩
  have d₀ : Defs Γ d Γ := fun _ h => get h
  have all : Defs Γ d Θ :=
    more r.na (more r.nl (more r.no (more r.ni
      (more r.nj (more r.np (more r.nt (more r.nz (more r.eo (more r.ei
        (more r.ej (more r.first (more r.middle (more r.last (more r.lt (d₀)))))))))))))))
  exact (go c args).supplyAll le_rfl all

private theorem readTwo {P U V : HF.Formula (n+2)}
    (g : Pf Γ (ex (ex (andF P (andF U V)))) d)
    (sp : depth (ex (ex (andF P (andF U V)))) ≤ 2000)
    (sq : depth Q ≤ 2^50)
    (go : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ U 48 → Pf Δ V 48 → depth P ≤ 2000 → depth U ≤ 2000 →
      Pf Δ (rename (Prepared.shiftSlots n 2) Q) h) :
    Pf Γ Q (max d (h+96)+3) := by
  let p := andF P (andF U V)
  have b : Pf (p :: Γ.map (rename (Prepared.shiftSlots n 2))) p 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=p) (v:=Q) g ?_
    (Strong.room (sp.trans (by decide))) ?_
  · rw [depth_ex,depth_ex] at sp
    have s := Strong.fit (p:=andF P (andF U V)) (by omega)
    rw [depth_and] at sp
    have c := Strong.fit (p:=andF U V) (by omega)
    rw [depth_and] at sp
    exact go (fun _ i => .tail _ (List.mem_map_of_mem i)) (b.left s)
      ((b.right s).left c) ((b.right s).right c) (by omega) (by omega)
  · unfold price Strong.K
    omega

private theorem assembled (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512)
    (eo : Pf Γ (numeralF o 0) 24) (ei : Pf Γ (numeralF i 0) 24)
    (ej : Pf Γ (numeralF j 0) 48)
    (p₁ : Pf Γ (pairF i j p) 48) (p₂ : Pf Γ (pairF x p t) 48)
    (p₃ : Pf Γ (pairF o t z) 48)
    (ea : Pf Γ (.eq x a) 24) (el : Pf Γ (.eq y l) 48) (lt : Pf Γ (.mem z y) 48) :
    IndexRows Γ a l o i j p t z 4096 := by
  have u := arg A ea p₂
  have lower := Strong.ap (Order.AtRank.mem (by decide) A.eq
    (Order.AtRank.refl (by decide) A.eq z) el) lt
  exact ⟨pad na (by decide),pad nl (by decide),pad (zeroGuard A eo) (by decide),
    pad (zeroGuard A ei) (by decide),pad (zeroGuard A ej) (by decide),
    pad (guardPair p₁) (by decide),pad (guardPair p₂) (by decide),
    pad (guardPair p₃) (by decide),pad eo (by decide),pad ei (by decide),pad ej (by decide),
    pad p₁ (by decide),pad u (by decide),pad p₃ (by decide),pad lower (by decide)⟩

open MP.Witness.Reach.Grow (litPair boundEq codeEq midEq)

private theorem innerEq (p : Fin n) :
    litPair p = ex (ex (andF (numeralF 1 0)
      (andF (numeralF 0 0) (pairF 1 0 p.succ.succ)))) := rfl

theorem openIndex (A : Base Γ) (na : Pf Γ (number a) 512)
    (nl : Pf Γ (number l) 512) (bound : Pf Γ (DecoderArithmetic.Path.bound a l) 536)
    (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t z, IndexRows Δ (f a) (f l) o i j p t z →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+2^227) := by
  have s := small a l
  rw [boundEq] at s bound
  refine pad (readTwo (h:=h+8000) bound s sm ?_) (by omega)
  intro Δ i v el lt sv _
  rw [codeEq] at v sv
  refine pad (readTwo (h:=h+7000) v sv (by rw [depth_rename];exact sm) ?_) (by omega)
  intro Θ j eo m p₃ _ mu
  rw [midEq] at m mu
  refine pad (readTwo (h:=h+6000) m mu (by rw [depth_rename,depth_rename];exact sm) ?_) (by omega)
  intro Ξ k ea u p₂ _ su
  rw [innerEq] at u su
  refine pad (readTwo (h:=4096+h) u su (by simp only [depth_rename];exact sm) ?_) (by omega)
  intro Λ r ei ej p₁ _ _
  have kr := Force.comp k r
  have jr := Force.comp j kr
  have ir := Force.comp i jr
  have o := carry kr eo
  have t := carry r p₂
  have z := carry kr p₃
  rw [Line.rename_num] at o
  rw [Line.rename_pair] at t z
  have rows := assembled (x:=3) (y:=6) (o:=5) (i:=1) (j:=0) (p:=2) (t:=4) (z:=7)
    (A.map ir) (MP.Witness.Reach.num ir na) (MP.Witness.Reach.num ir nl)
    o ei ej p₁ t z (carry r ea) (carry jr el) (carry jr lt)
  refine assumeRows rows ?_
  intro Ω b facts
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  have back := body (Force.comp ir b) 5 1 0 2 4 7 facts
  exact back

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
