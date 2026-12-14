import linalg

#check ScalarField
#check VectorSpace
#check span

def spans {field : ScalarField} (V : Type*) [vs : VectorSpace field V] {m : Nat} (v : Fin m → V) : Prop :=
  ∀ w : V, w ∈ span V v
