import linalg

#check ScalarField
#check VectorSpace
#check span

def spans {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : Prop :=
  ∀ w : V, w ∈ span V v

def linearly_independent {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : Prop :=
  ∀ a : Fin m -> field.scalar, linear_combination V a v = vs.zero -> a = fun _ => 0

def linearly_dependent {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : Prop :=
  ¬(linearly_independent V v)

theorem linear_dependence_lemma {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : (linearly_dependent V v → ∃ k, v k ∈ span V (fun (i : Fin (k - 1)) => v i)) ∧ (span V v = span V (fun (i : Fin (k - 1)) => v i)) := by
  constructor
  ·
  ·
