let NativeOwner = {
 Values: { get first() { return new BigNumber(37); }, get second() { return new BigNumber(53); } },
 Types: { Imported: class { static get second() { return new BigNumber(-1); } } },
 Generic: { zero: (rtd) => rtd.Default }
};
let OtherOwner = { Values: { get second() { return new BigNumber(67); } } };
