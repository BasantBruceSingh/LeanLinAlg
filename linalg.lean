import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.ApplyFun
open Complex
open ApplyFun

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

theorem zeroMulImpliesZero {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀ v, (vs.smul c v = vs.zero) ∧ (c ≠ 0)  → v = vs.zero := by
  intro v
  intro h
  rcases h with ⟨hp,hq⟩
  by_contra nh
  rw []

theorem zeroMulIsZero {field : ScalarField} (V : Type*) [vs : VectorSpace field V]: ∀(v:V), vs.smul 0 v = vs.zero := by
  intro v
  rw [zerozero]
  rw [vs.add_smul]
  obtain ⟨iv, h⟩ := uniqueAdditiveInverse (field := field) V (vs.smul 0 v)
  dsimp at h
  rcases h with ⟨hp,hq⟩

  apply_fun (fun u => vs.add u (vs.neg (vs.smul 0 u))) at
  rw [vs.add_assoc (vs.smul 0 v) (vs.smul 0 v) (vs.neg (vs.smul 0 v))]
  rw []
