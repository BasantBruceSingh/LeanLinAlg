import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.ApplyFun
open Complex

inductive ScalarField where
  | real
  | complex

abbrev ScalarField.scalar : ScalarField → Type
  | .real => ℝ
  | .complex => ℂ

abbrev Fn (field : ScalarField) (n : Nat) := Fin n -> field.scalar

noncomputable instance (field : ScalarField) :
    Field field.scalar := by
  cases field <;> infer_instance

noncomputable def fnAdd {field : ScalarField} {n : Nat} (v1 v2 : Fn field n) : Fn field n :=
  fun x => v1 x + v2 x

noncomputable def isZero (n : ℂ) : Bool := by
  classical
  exact if n = 0 then true else false

noncomputable def zero_n {field : ScalarField} (n : Nat) : Fn field n :=
  fun _ => 0

def map {field : ScalarField} {n : Nat} (f : field.scalar → field.scalar) (v : Fn field n) : Fn field n :=
  fun k => f (v k)

noncomputable def fnNeg {field : ScalarField} {n : Nat} (v : Fn field n) : Fn field n :=
  map (fun x => -x) v

noncomputable def fnSmul {field : ScalarField} {n : Nat} (a : field.scalar) (v : Fn field n) :=
  fun k => a * (v k)

class VectorSpace (field : ScalarField) (V : Type*) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : field.scalar → V → V

  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  neg_add : ∀ v, add (neg v) v = zero

  one_smul : ∀ v, smul 1 v = v
  mul_smul : ∀ a b v, smul (a * b) v = smul a (smul b v)
  smul_add : ∀ a u v, smul a (add  u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b v, smul (a + b) v = add (smul a v) (smul b v)

noncomputable instance fnVectorSpace {field : ScalarField} {n : Nat} : VectorSpace (field) (Fn field n) where
  zero := zero_n n
  add := fnAdd
  neg := fnNeg
  smul := fnSmul

  add_assoc := by
    intro v w u
    funext k
    dsimp[fnAdd]
    exact add_assoc (v k) (w k) (u k)


  add_comm := by
    intro u v
    funext k
    dsimp [fnAdd]
    exact add_comm (u k) (v k)

  zero_add := by
    intro v
    funext k
    dsimp [fnAdd]
    dsimp [zero_n]
    simp

  neg_add := by
    intro v
    funext k
    dsimp [fnAdd]
    dsimp [fnNeg]
    dsimp [map]
    dsimp [zero_n]
    simp

  one_smul := by
    intro v
    funext k
    dsimp[fnSmul]
    exact one_mul (v k)

  mul_smul := by
    intro a b v
    funext k
    dsimp[fnSmul]
    exact mul_assoc (a) (b) (v k)

  smul_add := by
    intro a u v
    funext k
    dsimp[fnSmul]
    dsimp[fnAdd]
    dsimp[fnSmul]
    exact mul_add (a) (u k) (v k)

  add_smul := by
    intro a b v
    funext k
    dsimp[fnSmul]
    dsimp[fnAdd]
    dsimp[fnSmul]
    exact add_mul (a) (b) (v k)

theorem uniqueAdditiveIdentity {field : ScalarField} (V: Type*) [vs : VectorSpace field V]: ∃!(x:V), (∀(y:V), vs.add x y = y) := by
  use vs.zero
  constructor
  . intro y
    exact vs.zero_add y
  . intro y h1
    by_contra nh2
    rw [← (h1 vs.zero)] at nh2
    rw [vs.add_comm] at nh2
    rw [vs.zero_add] at nh2
    contradiction



theorem uniqueAdditiveInverse {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀(v:V), (∃!(w:V), vs.add v w = vs.zero) := by
  intro v
  use (vs.neg v)
  constructor
  . dsimp
    rw [vs.add_comm]
    rw [vs.neg_add v]
  . intro w h
    by_contra nh
    rw [← vs.zero_add w] at nh
    rw [← vs.neg_add v] at nh
    rw [vs.add_assoc] at nh
    rw [h] at nh
    rw [vs.add_comm] at nh
    rw [vs.zero_add] at nh
    contradiction

theorem zerozero {field : ScalarField}: (0 : field.scalar) = 0 + 0 := by
  rw [add_zero]

theorem addNeg {field : ScalarField} (V : Type*) [vs : VectorSpace field V]:∀(v:V), vs.add v (vs.neg v) = vs.zero := by
  intro v
  rw [vs.add_comm]
  rw [vs.neg_add]

theorem negIsInverse {field : ScalarField} (V : Type*) [vs : VectorSpace field V]:∀(v w:V), vs.add v w = vs.zero → w = vs.neg v := by
  intro v w h
  obtain ⟨iv, hp, hq⟩ := uniqueAdditiveInverse (field := field) V v
  dsimp at hq
  have h3 := (hq (vs.neg v)) (addNeg V v)
  rw [← h3] at hp
  apply hq at h
  rw [h]
  rw [h3]

theorem zeroMul {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀(v:V), vs.smul 0 v = vs.zero := by
  intro v

  have h1 : vs.smul 0 v = vs.add (vs.smul 0 v) (vs.smul 0 v) := by
    rw [← vs.add_smul]
    rw [← zerozero]

  apply_fun (fun u => vs.add (vs.neg (vs.smul 0 v)) u) at h1
  rw [← vs.add_assoc] at h1
  rw [vs.neg_add] at h1
  rw [vs.zero_add] at h1
  rw [h1]

theorem negOneMul {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀ v : V, vs.neg v = vs.smul (-1:field.scalar) v  := by
  intro v

  have h1 : vs.add v (vs.smul (-1:field.scalar) v) = vs.zero := by
    conv =>
      left
      left
      rw [← vs.one_smul v]
    rw [← vs.add_smul]
    simp
    rw [zeroMul]

  apply_fun (fun u => vs.add (vs.neg v) u) at h1
  rw [← vs.add_assoc] at h1
  rw [vs.neg_add] at h1
  rw [vs.zero_add] at h1
  rw [vs.add_comm] at h1
  rw [vs.zero_add] at h1
  rw [h1]

theorem aZero {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀ a : field.scalar, vs.smul a vs.zero = vs.zero := by
  intro a

  have h1 : vs.smul a vs.zero = vs.add (vs.smul a vs.zero) (vs.smul a vs.zero) := by
    conv =>
      left
      rw [← vs.zero_add vs.zero]
      rw [vs.smul_add]

  apply_fun (fun u => vs.add u (vs.neg (vs.smul a vs.zero))) at h1
  rw[vs.add_assoc] at h1
  rw[addNeg] at h1
  rw[vs.add_comm] at h1
  rw[vs.zero_add] at h1
  rw[← h1]

class Subspace (field : ScalarField) (V : Type*) [vs : VectorSpace field V] where

  carrier : Set V

  zero_mem : vs.zero ∈ carrier

  add_mem : ∀ u v : V,
    u ∈ carrier → v ∈ carrier →
    vs.add u v ∈ carrier

  smul_mem : ∀ (a : field.scalar) (v : V),
    v ∈ carrier →
    vs.smul a v ∈ carrier

noncomputable def zeroSubspace {field : ScalarField} (V : Type*) [vs : VectorSpace field V] : Subspace field V where

  carrier := { v : V | v = vs.zero }

  zero_mem := by
    rfl

  add_mem := by
    intro u v hu hv
    change u = vs.zero at hu
    change v = vs.zero at hv
    change vs.add u v = vs.zero
    rw [hu, hv, vs.zero_add]

  smul_mem := by
    intro a v hv
    change v = vs.zero at hv
    change vs.smul a v = vs.zero
    rw [hv]
    exact aZero (field := field) V a



noncomputable def subspace_sum {field : ScalarField} (V : Type*) [vs : VectorSpace field V] (Vs : List (Subspace field V)) : Subspace field V :=
  match Vs with
  | [] => zeroSubspace V
  | hd::tl =>
    {
      carrier := { v : V | ∃v1 ∈ hd.carrier, ∃v2 ∈ (subspace_sum V tl).carrier, vs.add v1 v2 = v }

      zero_mem := by
        use vs.zero
        constructor
        · exact hd.zero_mem
        · use vs.zero
          constructor
          · exact (subspace_sum V tl).zero_mem
          · rw[vs.zero_add]


      add_mem := by
        intro u v hu hv
        obtain ⟨u1, hu1, u2, hu2, hequ⟩ := hu
        obtain ⟨v1, hv1, v2, hv2, heqv⟩ := hv
        use vs.add u1 v1
        constructor
        · exact hd.add_mem u1 v1 hu1 hv1
        · use vs.add u2 v2
          constructor
          · exact (subspace_sum V tl).add_mem u2 v2 hu2 hv2
          · rw [vs.add_assoc]
            rw [vs.add_comm u2 v2]
            rw [← vs.add_assoc v1 v2 u2]
            rw [heqv]
            rw [vs.add_comm v u2]
            rw [← vs.add_assoc u1 u2 v]
            rw [hequ]

      smul_mem := by
        intro a v h
        obtain ⟨v1, h1, v2, h2, heq⟩ := h
        use vs.smul a v1
        constructor
        · exact hd.smul_mem a v1 h1
        · use vs.smul a v2
          constructor
          · use (subspace_sum V tl).smul_mem a v2 h2
          · rw [← vs.smul_add]
            rw [heq]
      }



  /-Chapter 2: Span and Linear Independence-/

def linear_combination {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (c : Fin m -> field.scalar) (v : Fin m -> V) : V :=
  match m, c, v with
  | 0, _, _ => vs.zero
  | (_ + 1), c, v => vs.add (vs.smul (c 0) (v 0)) (linear_combination V (fun i => c i.succ) (fun i => v i.succ))

def span {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : Set V :=
  { w : V | ∃ c : Fin m → field.scalar, w = linear_combination V c v }

/--
theorem smallest_containing_subspace {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m -> V) : (∀ W : Subspace (field := field) V, (∀ i : Fin m, (v i) ∈ W.carrier) → span (field := field) V v ⊆ W.carrier) ∧ (∃ W : Subspace (field := field) V, span (field := field) V v = W.carrier ) := by
  constructor
  · intro W
    intro h
    intro u hu
    dsimp[span] at hu
    obtain ⟨c, hc⟩ := hu
    induction m generalizing u
    case zero =>
      rw [hc]
      dsimp[linear_combination]
      exact W.zero_mem
    case succ k ih =>
      rw [hc]
      dsimp[linear_combination]
      exact W.add_mem (vs.smul (c 0) (v 0)) (linear_combination V (fun i => c i.succ) (fun i => v i.succ)) (W.smul_mem (c 0) (v 0) (h 0) ) (ih (fun i => v i.succ) (fun i => h i.succ) (fun i => c i.succ) rfl)
  · use {
      carrier := span (field := field) V v

      zero_mem := by
        dsimp [span]
        use (fun _ => 0)
        induction m with
        | zero =>
          dsimp [linear_combination]
        | succ k ih =>
          rw [ih (fun i => v i.succ)]
          dsimp [linear_combination]
          rw [zeroMul]
          rw [vs.zero_add]

      add_mem := by
        intro u v1 hu hv
        dsimp [span]
        induction m generalizing u
        case zero =>
          dsimp [linear_combination]
          use (fun _ => 0)
          dsimp [span, linear_combination] at hu
          dsimp [span, linear_combination] at hv
          obtain ⟨c1, hc1⟩ := hu
          obtain ⟨c2, hc2⟩ := hv
          rw [hc1, hc2]
          rw [vs.zero_add]
        case succ k ih =>
          dsimp [linear_combination]
          obtain ⟨c1, hc1⟩ := hu
          obtain ⟨c2, hc2⟩ := hv
          dsimp [span] at ih

          have pih1 : ∃ c : Fin k → field.scalar, u = linear_combination V c (fun i => v i.succ) := by
            use (fun i => c1 i.succ)


          have pih2 : ∃ c : Fin k → field.scalar, v1 = linear_combination V c v := by
            use c2

          rw [ih (fun i => v i.succ) (vs.smul (c2 0) (v 0)) pih1 pih2]
          rfl

      smul_mem := by
        intro a v1 h
        dsimp [span]
        induction m with
        | zero =>
          dsimp [linear_combination]
          use (fun _ => 0)
          dsimp [span, linear_combination] at h
          obtain ⟨c, hc⟩ := h
          rw [hc]
          rw [aZero]
        | succ k ih =>
          dsimp [linear_combination]
          obtain ⟨c, hc⟩ := h
          use c
          dsimp [span] at ih

          have pih : ∃ c, v1 = linear_combination V c v := by
            use c
            exact hc

          rw [ih (fun i => v i.succ) pih]
          rw [hc]
          rw [hc]
    }
--/

theorem h : true := by
  sorry
