module
public import Surplus
public import Rows
public import Attain

/-!
# Lower bounds for nonoptimal clique sizes and shared neighbors
-/
@[expose] public section
namespace CliqueMinimum.Second
open GraphBound Finset
open scoped Classical

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

private theorem from_charge {m w e f : ℕ}
    (hc : (d+(n-d)%d)*2^((n-d)/d) + e ≤ m+d)
    (hw : 2^d-d+2^(d-1)*m+f ≤ w) :
    cost n d + (2^(d-1)*e+f) + 1 ≤ w := by
  have hp : d < 2^d := Nat.lt_two_pow_self
  have hm := Nat.le_mul_of_pos_right (d+(n-d)%d) (Nat.two_pow_pos ((n-d)/d))
  have hl := Nat.mul_le_mul_left (2^(d-1))
    (show ((d+(n-d)%d)*2^((n-d)/d)-d)+e ≤ m by omega)
  rw [Nat.mul_add] at hl
  unfold cost
  omega

private theorem shared_floor (hd : 4 ≤ d) (hs : d*d ≤ n) :
    localGap n d ≤ 2^(d-1)*(2^((n-d)/d)-2)+3*2^(d-2) := by
  let q := (n-d)/d
  have hq : 3 ≤ q := three hd hs
  have hp : 2 ≤ 2^q := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 2^(d-1) = 2^(d-2)*2 := by rw [← pow_succ,show d-2+1=d-1 by omega]
  have eq : 2^(d-1)*(2^q-2)+3*2^(d-2)=2^(d-2)*(2^(q+1)-1) := by
    rw [he,mul_assoc,mul_comm 3,← mul_add,pow_succ]
    congr 1
    omega
  rw [eq]
  unfold localGap
  dsimp only
  split
  · exact le_rfl
  · change 2^(d+q-2) ≤ _
    rw [show d+q-2=d-2+q by omega,pow_add]
    exact Nat.mul_le_mul_left _ (by rw [pow_succ];omega)

theorem fixed_floor (h : n = A.card + B.card) (hd : Disjoint A B)
    (hi : Indep G B) (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card) :
    cost n A.card + 1 ≤ W G (A ∪ B) := by
  have hw := addRows (G:=G) hd (charge G A B) (fun _ ht => coreRow hd hi hp ht)
  have hl := charge_lower hc hp
  have hb : n-A.card = B.card := by omega
  have hr := from_charge (n:=n) (d:=A.card) (m:=∑ i ∈ A, charge G A B i)
    (w:=W G (A ∪ B)) (e:=0) (f:=0) (by rwa [hb,add_zero]) (by rwa [add_zero])
  simpa using hr

theorem has_share (hn : 16 ≤ n) (h : n = A.card + B.card) (hd : Disjoint A B)
    (hi : Indep G B) (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card)
    (ha : A.card = n.sqrt) (hne : ¬∀ i ∈ A, side G B i = priv G A B i) :
    cost n n.sqrt + localGap n n.sqrt + 1 ≤ W G (A ∪ B) := by
  have hd4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hh : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∃ y ∈ B, G.Adj i y ∧ G.Adj j y := by
    by_contra h'
    refine hne fun i hia => ?_
    ext y
    rw [mem_priv]
    refine ⟨fun hy => ⟨hy, ?_⟩, And.left⟩
    intro j hja hjy
    exact Classical.byContradiction fun hji =>
      h' ⟨i,hia,j,hja,Ne.symm hji,y,(mem_side.mp hy).1,(mem_side.mp hy).2,hjy⟩
  obtain ⟨i,hia,j,hja,ne,y,yb,iy,jy⟩ := hh
  have hc' := shared_charge hc hp hia hja ne yb iy jy
  have hw := shared_rows hd hi hp (by omega) hia hja ne yb iy jy
  have hb : B.card = n-n.sqrt := by omega
  rw [ha,hb] at hc'
  rw [ha] at hw
  have hcost := from_charge (n:=n) (d:=n.sqrt) hc' hw
  have hl := shared_floor hd4 (Nat.sqrt_le n)
  omega

#print axioms fixed_floor
#print axioms has_share

end CliqueMinimum.Second

