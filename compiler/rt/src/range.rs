//! The keys of a table that begin with some values: they stand together in its order, so only these are gone through.
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::ops::Bound::{Included, Unbounded};

/// `$f`: of the keys `($a.., $b..)`, those that begin with `$a..`. `$Spot` is a place in the order of the keys: a key, or what
/// stands before all those that begin with these values.
macro_rules! beginning {
    ($f:ident $Spot:ident $Before:ident ($($a:ident $x:ident $i:tt),+) ($($b:ident $j:tt),+)) => {
        trait $Spot<$($a,)+ $($b),+> {
            fn spot(&self) -> (($(&$a,)+), Option<($(&$b,)+)>);
        }
        impl<$($a,)+ $($b),+> $Spot<$($a,)+ $($b),+> for ($($a,)+ $($b),+) {
            fn spot(&self) -> (($(&$a,)+), Option<($(&$b,)+)>) {
                (($(&self.$i,)+), Some(($(&self.$j,)+)))
            }
        }
        struct $Before<'k, $($a),+>($(&'k $a),+);
        impl<$($a,)+ $($b),+> $Spot<$($a,)+ $($b),+> for $Before<'_, $($a),+> {
            fn spot(&self) -> (($(&$a,)+), Option<($(&$b,)+)>) {
                (($(self.$i,)+), None)
            }
        }
        impl<$($a: Ord,)+ $($b: Ord),+> Ord for dyn $Spot<$($a,)+ $($b),+> + '_ {
            fn cmp(&self, o: &Self) -> Ordering {
                self.spot().cmp(&o.spot())
            }
        }
        impl<$($a: Ord,)+ $($b: Ord),+> PartialOrd for dyn $Spot<$($a,)+ $($b),+> + '_ {
            fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
                Some(self.cmp(o))
            }
        }
        impl<$($a: Ord,)+ $($b: Ord),+> PartialEq for dyn $Spot<$($a,)+ $($b),+> + '_ {
            fn eq(&self, o: &Self) -> bool {
                self.cmp(o) == Ordering::Equal
            }
        }
        impl<$($a: Ord,)+ $($b: Ord),+> Eq for dyn $Spot<$($a,)+ $($b),+> + '_ {}
        impl<'k, $($a: Ord + 'k,)+ $($b: Ord + 'k),+> Borrow<dyn $Spot<$($a,)+ $($b),+> + 'k> for ($($a,)+ $($b),+) {
            fn borrow(&self) -> &(dyn $Spot<$($a,)+ $($b),+> + 'k) {
                self
            }
        }
        pub fn $f<'k, $($a: Ord,)+ $($b: Ord,)+ V>(rows: &'k BTreeMap<($($a,)+ $($b),+), V>, $($x: &'k $a),+) -> impl Iterator<Item = &'k ($($a,)+ $($b),+)> {
            let before = $Before($($x),+);
            let from: &dyn $Spot<$($a,)+ $($b),+> = &before;
            rows.range::<dyn $Spot<$($a,)+ $($b),+>, _>((Included(from), Unbounded)).map(|r| r.0).take_while(move |k| $(k.$i == *$x)&&+)
        }
    };
}
beginning!(keys_from_1_of_2 Spot12 Before12 (A a 0) (B 1));
beginning!(keys_from_1_of_3 Spot13 Before13 (A a 0) (B 1, C 2));
beginning!(keys_from_2_of_3 Spot23 Before23 (A a 0, B b 1) (C 2));
beginning!(keys_from_1_of_4 Spot14 Before14 (A a 0) (B 1, C 2, D 3));
beginning!(keys_from_2_of_4 Spot24 Before24 (A a 0, B b 1) (C 2, D 3));
beginning!(keys_from_3_of_4 Spot34 Before34 (A a 0, B b 1, C c 2) (D 3));
